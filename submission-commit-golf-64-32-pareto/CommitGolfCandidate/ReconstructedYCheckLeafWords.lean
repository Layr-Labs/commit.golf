import CommitGolfCandidate.ReconstructedYCheckLeafPlan
import CommitGolfCandidate.ReconstructedCheckParentCall
import CommitGolfCandidate.ReconstructedCheckLeafGeometry
import CommitGolfCandidate.HidingSalts

/-! Lane Y: the checker's leaf block on actual data. The three oracle calls of the symbolic plan
(`YCheckLeafPlan`) are discharged against the machine, and the symbolic call operands and the final
registers are identified with the Y leaf (`yRows`, `yReply`) of the opened value and salt. -/

namespace CommitGolfCandidate.Reconstruction.YCheckLeafWords
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding Binding.Machine CheckValues CheckOracleMemory CheckRecorded
open CheckParentRun (loc ptr)
open YCheckLeafImage YCheckLeafPlan CheckLeafGeometry CheckLeafCall
open TwoPermutationPrototype TwoPermutationPrototype.Sampling TwoPermutationPrototype.RV64
open CommitGolfCandidate.YGate
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2048
attribute [local irreducible] readBuffer

/-! ### Oracle calls -/

private theorem read_n (s : MachineState) (src n : Nat) (b : BitVec (64*n)) (aligned : src%8=0)
    (words : ∀ i<n, s.getMem (BitVec.ofNat 64 (src+8*i))=b.extractLsb' (64*i) 64) :
    (readBuffer s src (8*n)).cast (by omega)=b :=
  CheckParentCall.read_words_eq s src n b aligned words

theorem compress_step (o : Oracle) (env : Env) (layout : CheckValues.Layout env table) (q : Nat) (key : BitVec 512)
    (site : Fin 7) (m : State) (s : MachineState) (h : Matches env m s) (safe : Safe table m.writes)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*oracleSite site)) (fields : callTestC q m)
    (inputs : ∀ i : Fin 8, (coperand q i).val env=key.extractLsb' (64*i.val) 64)
    (answers : ∀ i<4, env.answer q i=(o.compression key).extractLsb' (64*i) 64)
    (srcRoom : (physical env (carg q)).toNat+64≤MEMORY_BYTES) (dstRoom : (physical env (cdst q)).toNat+32≤MEMORY_BYTES)
    (srcA : (physical env (carg q)).toNat%8=0) (dstA : (physical env (cdst q)).toNat%8=0)
    (inOK : ∀ i : Fin 8, table.allowed (atIndex (carg q) i)=true)
    (outOK : ∀ i : Fin 4, table.allowed (atIndex (cdst q) i)=true) :
    ∃ t, Segment o 1 s t [.compression key (o.compression key)] ∧ Matches env (modelCallC q m) t ∧
      Safe table (modelCallC q m).writes := by
  obtain ⟨h5,h10,h11,h12,h13,words⟩ := fields
  generalize hsrc : (physical env (carg q)).toNat=src at srcRoom srcA
  generalize hdst : (physical env (cdst q)).toNat=dst at dstRoom dstA
  have srcP : physical env (carg q)=BitVec.ofNat 64 src := by rw [←hsrc];simp
  have dstP : physical env (cdst q)=BitVec.ofNat 64 dst := by rw [←hdst];simp
  have regs : s.getReg .x5=0 ∧ s.getReg .x10=BitVec.ofNat 64 src ∧ s.getReg .x11=64 ∧
      s.getReg .x12=BitVec.ofNat 64 dst ∧ s.getReg .x13=0 := by
    rw [h.regs .x5,h.regs .x10,h.regs .x11,h.regs .x12,h.regs .x13,h5,h10,h11,h12,h13]
    exact ⟨rfl,srcP,rfl,dstP,rfl⟩
  have read : readBuffer s src 64=encodeKey (decodeKey key) := by
    rw [encode_decode]
    have v := read_n s src 8 key srcA (fun i hi => by
      have w := look_sound env table layout m.writes (atIndex (carg q) i) (inOK ⟨i,hi⟩) safe
      rw [words ⟨i,hi⟩,inputs ⟨i,hi⟩,←h.mem,physical_index,srcP,←BitVec.ofNat_add] at w
      exact w.symm)
    change (readBuffer s src 64).cast _ = key at v
    rw [BitVec.cast_eq] at v
    exact v
  have sg : Segment o 1 s (CommitParents.callAfter s o dst (decodeKey key))
      [.compression (encodeKey (decodeKey key)) (o.compression (encodeKey (decodeKey key)))] :=
    (compress o site s src dst (decodeKey key) pc srcRoom dstRoom srcA dstA read regs).1
  have after : CommitParents.callAfter s o dst (decodeKey key)=writeBits s (BitVec.ofNat 64 dst) (o.compression key) := by
    unfold CommitParents.callAfter;rw [encode_decode]
  rw [after,encode_decode] at sg
  have destRoom : dst+8*4≤2^64 := by unfold MEMORY_BYTES at dstRoom;omega
  exact ⟨_,sg,reply env m s h (cdst q) q 4 (o.compression key) answers dst dstP dstA destRoom,
    safe_install table (cdst q) q m.writes safe 4 (fun i hi=>outOK ⟨i,hi⟩)⟩

private theorem read25 (s : MachineState) (src : Nat) (b : BitVec 1600) (aligned : src%8=0)
    (words : ∀ i < 25, s.getMem (BitVec.ofNat 64 (src+8*i))=b.extractLsb' (64*i) 64) :
    readBuffer s src 200=b := by
  have all := read_n s src 25 b aligned words
  change (readBuffer s src 200).cast _ = b at all
  rw [BitVec.cast_eq] at all
  exact all

private theorem syscall (o : Oracle) (site : Fin 7) (s : MachineState) (src dst : Nat) (data : Block)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*oracleSite site)) (srcRoom : src+200≤MEMORY_BYTES) (dstRoom : dst+200≤MEMORY_BYTES)
    (srcA : src%8=0) (dstA : dst%8=0) (read : readBuffer s src 200=data)
    (regs : s.getReg .x5=0 ∧ s.getReg .x10=BitVec.ofNat 64 src ∧ s.getReg .x11=200 ∧
      s.getReg .x12=BitVec.ofNat 64 dst ∧ s.getReg .x13=1) :
    Segment o 1 s (writeBits s (BitVec.ofNat 64 dst) (o.permutation data)) [.permutation data (o.permutation data)] := by
  have sv : (BitVec.ofNat 64 src).toNat=src := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at srcRoom;omega)]
  have dv : (BitVec.ofNat 64 dst).toNat=dst := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at dstRoom;omega)]
  have args : oracleInput s=some (.inr (.inl data)) := by
    have k : (s.getReg .x13).toNat=1 := by rw [regs.2.2.2.2];rfl
    unfold oracleInput;dsimp only;rw [k]
    simp [regs.2.1,regs.2.2.1,regs.2.2.2.1,rangeValid,sv,dv,srcA,dstA,srcRoom,dstRoom,read,PERMUTATION_WIDTH]
    congr 1
    exact (by simp : ∀ x : BitVec 1600, BitVec.ofNat 1600 x.toNat=x) data
  have sg:=call o site s (.inr (.inl data)) pc regs.1 args
  rw [regs.2.2.2.1] at sg
  exact sg

private theorem perm_allowed : (∀ i : Fin 25, table.allowed (atIndex parg i)=true) ∧
    (∀ i : Fin 25, table.allowed (atIndex pdst i)=true) := by decide

theorem perm_step (o : Oracle) (env : Env) (layout : CheckValues.Layout env table) (data : Block)
    (site : Fin 7) (m : State) (s : MachineState) (h : Matches env m s) (safe : Safe table m.writes)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*oracleSite site)) (fields : permTest m)
    (inputs : ∀ i : Fin 25, (poperand i).val env=data.extractLsb' (64*i.val) 64)
    (answers : ∀ i<25, env.answer 2 i=(o.permutation data).extractLsb' (64*i) 64)
    (srcRoom : (physical env parg).toNat+200≤MEMORY_BYTES) (dstRoom : (physical env pdst).toNat+200≤MEMORY_BYTES)
    (srcA : (physical env parg).toNat%8=0) (dstA : (physical env pdst).toNat%8=0) :
    ∃ t, Segment o 1 s t [.permutation data (o.permutation data)] ∧ Matches env (modelCallP m) t ∧
      Safe table (modelCallP m).writes := by
  obtain ⟨h5,h10,h11,h12,h13,words⟩ := fields
  generalize hsrc : (physical env parg).toNat=src at srcRoom srcA
  generalize hdst : (physical env pdst).toNat=dst at dstRoom dstA
  have srcP : physical env parg=BitVec.ofNat 64 src := by rw [←hsrc];simp
  have dstP : physical env pdst=BitVec.ofNat 64 dst := by rw [←hdst];simp
  have regs : s.getReg .x5=0 ∧ s.getReg .x10=BitVec.ofNat 64 src ∧ s.getReg .x11=200 ∧
      s.getReg .x12=BitVec.ofNat 64 dst ∧ s.getReg .x13=1 := by
    rw [h.regs .x5,h.regs .x10,h.regs .x11,h.regs .x12,h.regs .x13,h5,h10,h11,h12,h13]
    exact ⟨rfl,srcP,rfl,dstP,rfl⟩
  have read : readBuffer s src 200=data := by
    apply read25 s src _ srcA
    intro i hi
    have w := look_sound env table layout m.writes (atIndex parg i) (perm_allowed.1 ⟨i,hi⟩) safe
    rw [words ⟨i,hi⟩,inputs ⟨i,hi⟩,←h.mem,physical_index,srcP,←BitVec.ofNat_add] at w
    exact w.symm
  have sg := syscall o site s src dst data pc srcRoom dstRoom srcA dstA read regs
  have outRoom : dst+8*25≤2^64 := by unfold MEMORY_BYTES at dstRoom;omega
  exact ⟨_,sg,reply env m s h pdst 2 25 _ answers dst dstP dstA outRoom,
    safe_install table pdst 2 m.writes safe 25 (fun i hi=>perm_allowed.2 ⟨i,hi⟩)⟩

/-! ### Bit fields of the Y leaf -/

theorem words_of_entry (msg : Words 32) : entryWords (yEntryOf msg)=msg := by
  obtain ⟨e,he⟩ := (split_blocks_bijective 64 32 (by decide)).2 msg
  change entryWords e=msg at he
  subst he
  exact congrArg entryWords (y_entry_of_words e)

theorem entry_word (msg : Words 32) (j : Nat) (hj : j<32) :
    (yEntryOf msg).extractLsb' (64*j) 64=msg ⟨j,hj⟩ :=
  congrFun (words_of_entry msg) ⟨j,hj⟩

theorem extract_extract {n : Nat} (x : BitVec n) (a b c d : Nat) (h : c+d≤b) :
    (x.extractLsb' a b).extractLsb' c d=x.extractLsb' (a+c) d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and,show c+j<b by omega,Nat.add_assoc]

theorem window_bit (i : Index) (salt : BitVec 120) (q r : BitVec 256) (mid : BitVec 1024) (k : Nat) :
    (yWindow i salt q r mid).getLsbD k =
      if k<184 then q.getLsbD (64+k) else if k<192 then (yTagA i).getLsbD (k-184)
      else if k<440 then (decide (k-192<248) && r.getLsbD (k-192)) else if k<448 then (yTagB i).getLsbD (k-440)
      else if k<568 then salt.getLsbD (k-448) else if k<576 then (yTagC i).getLsbD (k-568)
      else mid.getLsbD (k-576) := by
  unfold yWindow
  simp only [BitVec.getLsbD_append,fOf,low248,BitVec.getLsbD_extractLsb',Nat.zero_add]
  split_ifs <;> first | rfl | omega | simp_all

theorem ex_bit {w : Nat} (x : BitVec w) (a k : Nat) (hk : k<64) : (x.extractLsb' a 64).getLsbD k=x.getLsbD (a+k) := by
  simp [BitVec.getLsbD_extractLsb',hk]

theorem salt_bit (n : Words 2) (j : Nat) (hj : j<120) :
    (ySaltOf n).getLsbD j=if j<64 then (n 0).getLsbD j else (n 1).getLsbD (j-64) := by
  unfold ySaltOf
  rw [BitVec.getLsbD_append]
  split_ifs with h
  · rfl
  · simp [BitVec.getLsbD_setWidth,show j-64<56 by omega]

private theorem word_ext (x y : Word) (h : ∀ j<64, x.getLsbD j=y.getLsbD j) : x=y :=
  BitVec.eq_of_getLsbD_eq (fun j hj => h j hj)

theorem sb_bit (env : Env) (old v : Term) (j : Nat) (hj : j<64) :
    ((sbWord old v 7).val env).getLsbD j=if j<56 then (old.val env).getLsbD j else (v.val env).getLsbD (j-56) := by
  have mask : ∀ j : Fin 64, (~~~(0xFF#64 <<< (7*8))).getLsbD j.val=decide (j.val<56) := by decide +kernel
  have mj := mask ⟨j,hj⟩
  have s56 : (56 : BitVec 64).toNat%64=56 := by decide
  have s7 : (BitVec.ofNat 64 (7*8)).toNat%64=56 := by decide
  simp only [sbWord,Term.val,Bin.run]
  rw [s56,s7,BitVec.getLsbD_or,BitVec.getLsbD_and,mj,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases h : j<56
  · simp [h]
  · have e : 56+(j-56)=j := by omega
    have l : j-56<64 := by omega
    simp [h,hj,e,l]

theorem ofNat_bit (x j : Nat) (hj : j<64) : (BitVec.ofNat 64 x).getLsbD j=x.testBit j := by
  rw [BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and]

theorem tag_bits (idx : Index) (j : Nat) (hj : j<8) :
    (yTagA idx).getLsbD j=idx.val.testBit j ∧ (yTagB idx).getLsbD j=idx.val.testBit (8+j) ∧
      (yTagC idx).getLsbD j=idx.val.testBit (16+j) := by
  refine ⟨?_,?_,?_⟩
  · rw [yTagA,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and]
  · simp only [yTagB,BitVec.getLsbD_ofNat,hj,decide_true,Bool.true_and]
    rw [show (256:Nat)=2^8 by norm_num,Nat.testBit_div_two_pow,Nat.add_comm]
  · simp only [yTagC,BitVec.getLsbD_ofNat,hj,decide_true,Bool.true_and]
    rw [show (65536:Nat)=2^16 by norm_num,Nat.testBit_div_two_pow,Nat.add_comm]

/-! ### The concrete environment -/

/-- The symbolic environment of the leaf block: answers 0/1 are `q`/`r`, answer 2 is the permutation reply. -/
def yenv (g : Geometry) (s : MachineState) (o : Oracle) (idx : Index) (n : Words 2) (msg : Words 32) : Env where
  initial:=s
  base:=fun r=>BitVec.ofNat 64 (base g r)
  zero:=rfl
  answer:=fun q i=>
    if q=0 then (o.compression (yQKey (yEntryOf msg))).extractLsb' (64*i) 64
    else if q=1 then (o.compression (yRKey (yEntryOf msg))).extractLsb' (64*i) 64
    else (o.permutation (yInput o.compression idx (ySaltOf n) (yEntryOf msg))).extractLsb' (64*i) 64

private theorem phys (g : Geometry) (s : MachineState) (o : Oracle) (idx : Index) (n : Words 2) (msg : Words 32) (a : Loc) :
    physical (yenv g s o idx n msg) a=BitVec.ofNat 64 (base g a.region+a.offset.toNat) := by
  unfold physical yenv;rw [BitVec.ofNat_add];simp

theorem phys_loc (g : Geometry) (s : MachineState) (o : Oracle) (idx : Index) (n : Words 2) (msg : Words 32)
    (r k : Nat) (small : k<2^64) :
    physical (yenv g s o idx n msg) (loc r k)=BitVec.ofNat 64 (base g r+k) := by
  rw [phys];change BitVec.ofNat 64 (base g r+k%2^64)=_;rw [Nat.mod_eq_of_lt small]

private theorem allowed {a : Loc} (v : table.allowed a=true) :
    a.offset.toNat%8=0 ∧ ((a.region=1 ∧ a.offset.toNat+8≤2400) ∨ (a.region=2 ∧ a.offset.toNat+8≤256)) := by
  obtain ⟨r,k⟩:=a
  change (_ && _)=true at v
  rw [Bool.and_eq_true] at v
  obtain ⟨align,rng⟩:=v
  change decide (k.toNat%8=0)=true at align
  have al:=of_decide_eq_true align
  refine ⟨al,?_⟩
  change (r=1 ∧ k.toNat+8≤2400) ∨ (r=2 ∧ k.toNat+8≤256)
  cases r with
  | zero=>cases rng
  | succ r=>
    cases r with
    | zero=>change decide (k.toNat<2400)=true at rng;have:=of_decide_eq_true rng;omega
    | succ r=>
      cases r with
      | zero=>change decide (k.toNat<256)=true at rng;have:=of_decide_eq_true rng;omega
      | succ r=>cases rng

theorem layout (g : Geometry) (placed : Placed g) (s : MachineState) (marker : s.getMem (BitVec.ofNat 64 (g.frame+16))=3633)
    (o : Oracle) (idx : Index) (n : Words 2) (msg : Words 32) : CheckValues.Layout (yenv g s o idx n msg) table := by
  have room (a : Loc) (v : table.allowed a=true) :
      base g a.region + a.offset.toNat+8≤MEMORY_BYTES ∧ base g a.region%8=0 := by
    rcases (allowed v).2 with ⟨r,h⟩|⟨r,h⟩ <;> rw [r]
    · change g.frame+a.offset.toNat+8≤MEMORY_BYTES ∧ _
      exact ⟨by have:=placed.frameRoom;omega,placed.frameA⟩
    · change g.message+a.offset.toNat+8≤MEMORY_BYTES ∧ _
      exact ⟨by have:=placed.msgRoom;omega,placed.msgA⟩
  constructor
  · intro a v
    obtain ⟨b,al⟩:=room a v
    rw [phys]
    simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at b;omega : base g a.region+a.offset.toNat<2^64),
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨b,by have:=(allowed v).1;omega⟩
  · intro a b va vb eq
    rw [phys,phys] at eq
    have num:=congrArg BitVec.toNat eq
    have x:=(room a va).1;have y:=(room b vb).1
    unfold MEMORY_BYTES at x y
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :base g a.region+a.offset.toNat<2^64),
      Nat.mod_eq_of_lt (by omega :base g b.region+b.offset.toNat<2^64)] at num
    have same : a.region=b.region := by
      rcases (allowed va).2 with ⟨ra,ha⟩|⟨ra,ha⟩ <;> rcases (allowed vb).2 with ⟨rb,hb⟩|⟨rb,hb⟩ <;>
        simp only [ra,rb,base] at num ⊢ <;> have:=placed.apart <;> omega
    have offsets : a.offset=b.offset := by apply BitVec.eq_of_toNat_eq;rw [same] at num;omega
    cases a;cases b;simp_all
  · intro a w init
    change (if a=loc 1 16 then some 3633 else none)=some w at init
    split at init <;> try contradiction
    rename_i atMarker;subst a;cases init
    change s.getMem _=_
    rw [phys_loc _ _ _ _ _ _ _ _ (by decide)];exact marker

/-- The value data, the position and the salt registers at block entry. -/
structure Source (g : Geometry) (s : MachineState) (idx : Index) (n : Words 2) (msg : Words 32) : Prop where
  index : s.getReg .x16=BitVec.ofNat 64 idx.val
  nonceLow : s.getReg .x14=n 0
  nonceHigh : s.getReg .x15=n 1
  data : ∀ i : Fin 32, s.getMem (BitVec.ofNat 64 (g.message+8*i.val))=msg i

section
variable (g : Geometry) (placed : Placed g) (s : MachineState) (o : Oracle) (idx : Index) (n : Words 2)
  (msg : Words 32) (src : Source g s idx n msg)
include placed src

private theorem old_word (j : Nat) (hj : j<32) :
    (Term.old (loc 2 (8*j))).val (yenv g s o idx n msg)=msg ⟨j,hj⟩ := by
  have := placed.msgRoom
  change s.getMem (physical (yenv g s o idx n msg) (loc 2 (8*j)))=_
  rw [phys_loc _ _ _ _ _ _ _ _ (by omega)]
  exact src.data ⟨j,hj⟩

theorem q_inputs (i : Fin 8) :
    (coperand 0 i).val (yenv g s o idx n msg)=(yQKey (yEntryOf msg)).extractLsb' (64*i.val) 64 := by
  have hi := i.isLt
  rw [yQKey,extract_extract _ _ _ _ _ (by omega),Nat.zero_add,entry_word msg i.val (by omega)]
  simp only [coperand,Nat.mul_zero,Nat.add_zero]
  exact old_word g placed s o idx n msg src i.val (by omega)

theorem r_inputs (i : Fin 8) :
    (coperand 1 i).val (yenv g s o idx n msg)=(yRKey (yEntryOf msg)).extractLsb' (64*i.val) 64 := by
  have hi := i.isLt
  rw [yRKey,extract_extract _ _ _ _ _ (by omega),show 1536+64*i.val=64*(i.val+24) by omega,
    entry_word msg (i.val+24) (by omega)]
  simp only [coperand,Nat.mul_one]
  exact old_word g placed s o idx n msg src (i.val+24) (by omega)

theorem window_inputs (i : Fin 25) :
    (poperand i).val (yenv g s o idx n msg)=
      (yInput o.compression idx (ySaltOf n) (yEntryOf msg)).extractLsb' (64*i.val) 64 := by
  have hi := i.isLt
  have aq (k : Nat) : (Term.answer 0 k).val (yenv g s o idx n msg)=
      (o.compression (yQKey (yEntryOf msg))).extractLsb' (64*k) 64 := rfl
  have ar (k : Nat) : (Term.answer 1 k).val (yenv g s o idx n msg)=
      (o.compression (yRKey (yEntryOf msg))).extractLsb' (64*k) 64 := rfl
  have x16 : (Term.reg .x16).val (yenv g s o idx n msg)=BitVec.ofNat 64 idx.val := src.index
  have x14 : (Term.reg .x14).val (yenv g s o idx n msg)=n 0 := src.nonceLow
  have x15 : (Term.reg .x15).val (yenv g s o idx n msg)=n 1 := src.nonceHigh
  have s8 : (8#64).toNat%64=8 := by decide
  have s16 : (16#64).toNat%64=16 := by decide
  have v8 : (Term.bin .shr (.reg .x16) (.lit 8)).val (yenv g s o idx n msg)=BitVec.ofNat 64 idx.val >>> 8 := by
    show s.getReg .x16 >>> ((8#64).toNat%64)=_
    rw [s8,src.index]
  have v16 : (Term.bin .shr (.reg .x16) (.lit 16)).val (yenv g s o idx n msg)=BitVec.ofNat 64 idx.val >>> 16 := by
    show s.getReg .x16 >>> ((16#64).toNat%64)=_
    rw [s16,src.index]
  have tgt (k : Nat) (hk : k<64) : ((yInput o.compression idx (ySaltOf n) (yEntryOf msg)).extractLsb' (64*i.val) 64).getLsbD k=
      (if 64*i.val+k<184 then (o.compression (yQKey (yEntryOf msg))).getLsbD (64+(64*i.val+k))
      else if 64*i.val+k<192 then (yTagA idx).getLsbD (64*i.val+k-184)
      else if 64*i.val+k<440 then (decide (64*i.val+k-192<248) && (o.compression (yRKey (yEntryOf msg))).getLsbD (64*i.val+k-192))
      else if 64*i.val+k<448 then (yTagB idx).getLsbD (64*i.val+k-440)
      else if 64*i.val+k<568 then (ySaltOf n).getLsbD (64*i.val+k-448)
      else if 64*i.val+k<576 then (yTagC idx).getLsbD (64*i.val+k-568)
      else (yMid (yEntryOf msg)).getLsbD (64*i.val+k-576)) := by
    simp only [yInput,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and]
    exact window_bit _ _ _ _ _ _
  have tb := fun j hj => tag_bits idx j hj
  apply word_ext
  intro k hk
  rw [tgt k hk]
  by_cases c0 : i.val<2
  · rw [show poperand i.val=.answer 0 (i.val+1) by simp [poperand,c0]]
    rw [aq,ex_bit _ _ _ hk,if_pos (show 64*i.val+k<184 by omega)]
    congr 1;omega
  by_cases c2 : i.val=2
  · rw [show poperand i.val=sbWord (.answer 0 3) (.reg .x16) 7 by simp [poperand,c0,c2]]
    rw [sb_bit _ _ _ _ hk,aq,x16]
    by_cases kl : k<56
    · rw [if_pos kl,ex_bit _ _ _ hk,if_pos (show 64*i.val+k<184 by omega)]
      congr 1;omega
    · rw [if_neg kl,ofNat_bit idx.val (k-56) (by omega),if_neg (show ¬ 64*i.val+k<184 by omega),if_pos (show 64*i.val+k<192 by omega),(tb (64*i.val+k-184) (by omega)).1]
      congr 1;omega
  by_cases c3 : i.val<6
  · rw [show poperand i.val=.answer 1 (i.val-3) by simp [poperand,c0,c2,c3]]
    rw [ar,ex_bit _ _ _ hk,if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),if_pos (show 64*i.val+k<440 by omega),
      decide_eq_true (show 64*i.val+k-192<248 by omega),Bool.true_and]
    congr 1;omega
  by_cases c6 : i.val=6
  · rw [show poperand i.val=sbWord (.answer 1 3) (.bin .shr (.reg .x16) (.lit 8)) 7 by simp [poperand,c0,c2,c3,c6]]
    rw [sb_bit _ _ _ _ hk,ar,v8]
    by_cases kl : k<56
    · rw [if_pos kl,ex_bit _ _ _ hk,if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),if_pos (show 64*i.val+k<440 by omega),
        decide_eq_true (show 64*i.val+k-192<248 by omega),Bool.true_and]
      congr 1;omega
    · rw [if_neg kl,BitVec.getLsbD_ushiftRight,ofNat_bit idx.val (8+(k-56)) (by omega),if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),
        if_neg (show ¬ 64*i.val+k<440 by omega),if_pos (show 64*i.val+k<448 by omega),(tb (64*i.val+k-440) (by omega)).2.1]
      congr 1;omega
  by_cases c7 : i.val=7
  · rw [show poperand i.val=.reg .x14 by simp [poperand,c0,c2,c3,c6,c7]]
    rw [x14,if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),if_neg (show ¬ 64*i.val+k<440 by omega),if_neg (show ¬ 64*i.val+k<448 by omega),if_pos (show 64*i.val+k<568 by omega),
      salt_bit n (64*i.val+k-448) (by omega),if_pos (show 64*i.val+k-448<64 by omega)]
    congr 1;omega
  by_cases c8 : i.val=8
  · rw [show poperand i.val=sbWord (.reg .x15) (.bin .shr (.reg .x16) (.lit 16)) 7 by simp [poperand,c0,c2,c3,c6,c7,c8]]
    rw [sb_bit _ _ _ _ hk,x15,v16]
    by_cases kl : k<56
    · rw [if_pos kl,if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),if_neg (show ¬ 64*i.val+k<440 by omega),if_neg (show ¬ 64*i.val+k<448 by omega),if_pos (show 64*i.val+k<568 by omega),
        salt_bit n (64*i.val+k-448) (by omega),if_neg (show ¬ 64*i.val+k-448<64 by omega)]
      congr 1;omega
    · rw [if_neg kl,BitVec.getLsbD_ushiftRight,ofNat_bit idx.val (16+(k-56)) (by omega),if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),
        if_neg (show ¬ 64*i.val+k<440 by omega),if_neg (show ¬ 64*i.val+k<448 by omega),if_neg (show ¬ 64*i.val+k<568 by omega),if_pos (show 64*i.val+k<576 by omega),(tb (64*i.val+k-568) (by omega)).2.2]
      congr 1;omega
  · rw [show poperand i.val=.old (loc 2 (8*(i.val-1))) by simp [poperand,c0,c2,c3,c6,c7,c8]]
    rw [old_word g placed s o idx n msg src (i.val-1) (by omega),←entry_word msg (i.val-1) (by omega),
      ex_bit _ _ _ hk,if_neg (show ¬ 64*i.val+k<184 by omega),if_neg (show ¬ 64*i.val+k<192 by omega),if_neg (show ¬ 64*i.val+k<440 by omega),if_neg (show ¬ 64*i.val+k<448 by omega),if_neg (show ¬ 64*i.val+k<568 by omega),if_neg (show ¬ 64*i.val+k<576 by omega),yMid,BitVec.getLsbD_extractLsb',
      decide_eq_true (show 64*i.val+k-576<1024 by omega),Bool.true_and]
    congr 1;omega

theorem q_answers (i : Nat) (hi : i<4) : (yenv g s o idx n msg).answer 0 i=
    (o.compression (yQKey (yEntryOf msg))).extractLsb' (64*i) 64 := rfl
theorem r_answers (i : Nat) (hi : i<4) : (yenv g s o idx n msg).answer 1 i=
    (o.compression (yRKey (yEntryOf msg))).extractLsb' (64*i) 64 := rfl
theorem p_answers (i : Nat) (hi : i<25) : (yenv g s o idx n msg).answer 2 i=
    (o.permutation (yInput o.compression idx (ySaltOf n) (yEntryOf msg))).extractLsb' (64*i) 64 := rfl

end

theorem digest_bit (b : Block) (k : Nat) (hk : k<256) :
    (leafDigestW 240 b).getLsbD k=(decide (k<240) && b.getLsbD k) := by
  simp only [leafDigestW,truncDigestW,outputDigest,BitVec.getLsbD_ofNat,Nat.testBit_mod_two_pow,
    BitVec.testBit_toNat,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,Nat.zero_add]
  all_goals (cases decide (k<240) <;> simp)

theorem feed_bit (q : BitVec 256) (j : Nat) :
    @BitVec.getLsbD PERMUTATION_WIDTH (yFeed q) j=(decide (j<64) && q.getLsbD j) := by
  show @BitVec.getLsbD 1600 ((ffOf q).setWidth 1600) j=_
  by_cases h : j<64
  · simp [ffOf,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',h,show j<1600 by omega]
  · simp [ffOf,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',h]

theorem reply_digest (P F : Block) (q : BitVec 256) (hF : ∀ j, F.getLsbD j=(decide (j<64) && q.getLsbD j)) (i : Fin 4) :
    (leafDigestW 240 (BitVec.xor P F)).extractLsb' (64*i.val) 64=
      if i.val=0 then P.extractLsb' 0 64 ^^^ q.extractLsb' 0 64
      else if i.val=3 then (P.extractLsb' 192 64 <<< (16 : Nat)) >>> (16 : Nat) else P.extractLsb' (64*i.val) 64 := by
  have hi := i.isLt
  apply word_ext
  intro k hk
  rw [ex_bit _ _ _ hk,digest_bit _ _ (by omega)]
  show (decide _ && (P ^^^ F).getLsbD _)=_
  rw [BitVec.getLsbD_xor,hF]
  by_cases z : i.val=0
  · rw [if_pos z,BitVec.getLsbD_xor,ex_bit _ _ _ hk,ex_bit _ _ _ hk]
    simp [z,hk,show k<240 by omega,show k<1600 by omega]
  by_cases t : i.val=3
  · rw [if_neg z,if_pos t,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
    by_cases kl : k<48
    · simp [t,kl,hk,BitVec.getLsbD_extractLsb',show 192+k<240 by omega,show 16+k<64 by omega,
        show ¬ 192+k<64 by omega,show 192+k<1600 by omega]
    · simp [t,show ¬ 192+k<240 by omega,show ¬ 16+k<64 by omega]
  · rw [if_neg z,if_neg t,ex_bit _ _ _ hk]
    simp [show 64*i.val+k<240 by omega,show ¬ 64*i.val+k<64 by omega,show 64*i.val+k<1600 by omega]

/-- The four result registers of the block are the low 240 bits of the folded reply. -/
theorem digest_words (o : Oracle) (env : Env) (idx : Index) (n : Words 2) (msg : Words 32)
    (a0 : ∀ i<4, env.answer 0 i=(o.compression (yQKey (yEntryOf msg))).extractLsb' (64*i) 64)
    (a2 : ∀ i<25, env.answer 2 i=(o.permutation (yInput o.compression idx (ySaltOf n) (yEntryOf msg))).extractLsb' (64*i) 64)
    (i : Fin 4) : (digestWord i).val env=(leafDigestW 240 (leafReply o idx n msg)).extractLsb' (64*i.val) 64 := by
  have hi := i.isLt
  have r := reply_digest (o.permutation (yInput o.compression idx (ySaltOf n) (yEntryOf msg)))
    (yFeed (o.compression (yQKey (yEntryOf msg)))) (o.compression (yQKey (yEntryOf msg)))
    (feed_bit (o.compression (yQKey (yEntryOf msg)))) i
  have e : leafReply o idx n msg=BitVec.xor (o.permutation (yInput o.compression idx (ySaltOf n) (yEntryOf msg)))
      (yFeed (o.compression (yQKey (yEntryOf msg)))) := rfl
  rw [e,r]
  by_cases z : i.val=0
  · rw [if_pos z,show digestWord i.val=.bin .bitXor (.answer 2 0) (.answer 0 0) by simp [digestWord,z]]
    show env.answer 2 0 ^^^ env.answer 0 0=_
    rw [a2 0 (by omega),a0 0 (by omega)]
    rfl
  by_cases t : i.val=3
  · rw [if_neg z,if_pos t,show digestWord i.val=.bin .shr (.bin .shl (.answer 2 3) (.lit 16)) (.lit 16) by
      simp [digestWord,z,t]]
    have s16 : (16 : BitVec 64).toNat%64=16 := by decide
    show (env.answer 2 3 <<< ((16 : BitVec 64).toNat%64)) >>> ((16 : BitVec 64).toNat%64)=_
    rw [s16,a2 3 (by omega)]
  · rw [if_neg z,if_neg t,show digestWord i.val=.answer 2 i.val by simp [digestWord,z,t]]
    show env.answer 2 i.val=_
    rw [a2 i.val (by omega)]

end CommitGolfCandidate.Reconstruction.YCheckLeafWords
