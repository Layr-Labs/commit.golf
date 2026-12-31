import CommitGolfCandidate.C20B.Root
import CommitGolfCandidate.C19B.OpenCache

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def hintRead (d : TD) (a : Nat) := d.extractLsb' (8*(a-4311744512)) 256

/-- The extra facts are about precisely the serialized trapdoor, not auxiliary advice. -/
def CachedPath (td : TD) (o : Oracle) (i : Index) :=
  Hints (hintRead td) (nodes (sparse td) o.compression) (i.val/64)

theorem cached_path {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) : CachedPath r.2 o i := by
  have hi : i.val < 16777216 := i.isLt
  let g := i.val/64
  have hg : g < 262144 := by unfold g; omega
  have h := ok.2.cache g hg
  have cell (j : Nat) : hintRead r.2 (4311744512 + cacheOff g j) = (sparse r.2).cell g j := by
    unfold hintRead; rw [Nat.add_sub_cancel_left]; rfl
  change Hints (hintRead r.2) (nodes (sparse r.2) o.compression) g
  unfold Hints
  rw [show twins g = 4311744512 + cacheOff g 8 by unfold twins cacheOff; omega,
      show 4311744512 + cacheOff g 8 + 32 = 4311744512 + cacheOff g 9 by unfold cacheOff; omega,
      show spare g = 4311744512 + cacheOff g (16-15*(g%2)) by unfold spare cacheOff; omega,
      cell,cell,cell]
  rw [read_node ok.2 _ (by unfold rebuilt; omega) (by unfold TagClass rebuilt;omega),
      read_node ok.2 _ (by unfold rebuilt; omega) (by unfold TagClass rebuilt;omega),
      read_node ok.2 _ (by unfold C19B.retained; omega) (by unfold TagClass C19B.retained;omega)]
  exact h

theorem Stored.hint {td : TD} {s : MachineState} (st : Stored td s) (a : Nat)
    (lo : 4311744512 ≤ a) (hi : a+32 ≤ 16928210944) (al : a%8=0) :
    readBuffer s a 32 = hintRead td a := by
  have eq := st.read (a-4311744512) 32 (by omega) (by omega)
  rw [show 4311744512+(a-4311744512) = a by omega] at eq
  exact eq

/-- In an even group the left half survives, and in an odd group the right
half survives. The required sibling is the *opposite* of bit 5. -/
theorem cached_target (i : Index) :
    ((LENGTH+i.val)/2^5) ^^^ 1 =
      if i.val/32%2 = i.val/64%2 then rebuilt (i.val/64) else C19B.retained (i.val/64) := by
  change ((16777216+i.val)/32) ^^^ 1 = _
  unfold rebuilt C19B.retained
  by_cases e : (16777216+i.val)/32 % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e)]; split <;> omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega : (16777216+i.val)/32 % 2 = 1))]; split <;> omega

/-- The same ROM-checked paths in the fixed-oracle evaluator. -/
theorem cache_fixed_walk (o : Oracle) {s t : MachineState} {n : Nat}
    (h : CacheWalk s t n) : FixedCut o s n n 0 (· = t) := by
  induction h with
  | done => exact ⟨_,rfl,fun _ => by simp [Execution.charge]⟩
  | @step s v t p n i pc op ne run cost next ih =>
    have one := fixedOrd (o := o) pc op ne run
    rw [cost] at one
    refine one.bind (m := n) (d := n) (r := 0) ?_
    rintro _ rfl
    exact ih

private theorem cache_fixed_pre (o : Oracle) {s : MachineState} (pc : At 3200 s)
    (x4 : s.getReg .x4 = 92160#64) :
    let k := (s.getReg .x19).toNat / 32 % 8
    FixedCut o s 8 11 0 (fun t => At (22017 + 8*k) t ∧ t = cachePre s) := by
  refine (fixedStraight (o := o) pc cache_code (cache_ok s)).bind
    (m := 2) (d := 2) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  obtain ⟨hpc, wlk⟩ := cache_pre_walk s pt x4
  apply (cache_fixed_walk o wlk).imp
  rintro _ rfl
  exact ⟨hpc, rfl⟩

theorem cached_emit (o : Oracle) (td : TD) (i : Index) {s : MachineState} {b : Nat} {fs : Fields}
    (pc : At 3200 s) (low : Low s) (k : Consts s) (pick : Chosen i s)
    (stored : Stored td s) (hint : CachedPath td o i) (stream : StreamsL 152 (shadow s) b fs)
    (room : Room b (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))])) :
    Reaches o s (fun t => At 3250 t ∧ Keep s t ∧ Frame s t ∧ CachedCursors t ∧
      StreamsL 176 t b (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))])) := by
  let g := i.val/64
  have hi : i.val < 16777216 := i.isLt
  have gl : g < 262144 := by unfold g; omega
  have ix : (s.getReg .x19).toNat = i.val := by
    rw [pick.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let arm := (s.getReg .x19).toNat / 32 % 8
  have args := cache_pre_regs low k
  dsimp only at args
  obtain ⟨op_ecall, op_trim⟩ := cache_arm_ops arm (Nat.mod_lt _ (by decide))
  refine (cache_fixed_pre o pc k.x4).reaches.bind ?_
  rintro _ ⟨pt,rfl⟩
  let t := cachePre s
  have arg1 : t.getReg .x10 = bv (twins g) := by unfold g; rw [← ix]; exact args.1
  have row : Row (twins g) 1792 (t.getReg .x6).toNat t :=
    row_any _ _ low.tag arg1 low.bytes args.2 low.kind
  have st : Stored td t := stored
  have l := st.hint (twins g) (by unfold twins; omega) (by unfold twins; omega) (by unfold twins; omega)
  have r := st.hint (twins g+32) (by unfold twins; omega) (by unfold twins; omega) (by unfold twins; omega)
  have len : LENGTH = 16777216 := rfl
  refine (rebuild_cut o td (p := 22017 + 8*arm) (n := rebuilt g) pt op_ecall op_trim row
    (by unfold twins;omega) (by decide) (by unfold twins;omega) (by decide)
    (by unfold rebuilt;omega) (by unfold rebuilt;omega) (if_pos (by unfold rebuilt;omega)).symm
    (l.trans hint.1) (r.trans hint.2.1)).reaches.bind ?_
  rintro v ⟨pv,res⟩
  have same : SameRegs t v := ⟨fun x lo _ => res.2.2 x (Or.inr (by omega)),res.2.1⟩
  have keep := (cache_pre_keep s).trans same.keepR
  have fr : Frame s v := ⟨keep.save.rest,fun x lo _ => res.2.2 x (Or.inr (by omega))⟩
  have arm_v : (v.getReg .x19).toNat / 32 % 8 = arm := by rw [same.reg .x19, cachePre_x19]
  have pv' : At (22019 + 8*((v.getReg .x19).toNat / 32 % 8)) v := by
    rw [arm_v]; unfold At at pv ⊢; omega
  obtain ⟨pp, post_wlk⟩ := cache_post_walk v pv'
  refine (cache_fixed_walk o post_wlk).reaches.bind ?_
  rintro q rfl
  have keepq : Keep s (cachePost v) := keep.trans (cache_post_keep v)
  have frq : Frame s (cachePost v) := fr.trans ⟨(cache_post_keep v).save.rest, fun _ _ _ => rfl⟩
  have val : readBuffer (cachePost v) (chosenAt i.val) 32 =
      nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1) := by
    change readBuffer v (chosenAt i.val) 32 = _
    rw [cached_target,chosenAt]; split
    · exact res.1
    · exact ((fr.stored stored).hint (spare g) (by unfold spare; omega) (by unfold spare; omega)
        (by unfold spare; omega)).trans hint.2.2
  have cr := stream.cursor
  have moved : StreamsL 152 (shadow (cachePost v)) b fs := stream.move room.left
    (fun x lo => res.2.2 x (Or.inr (by unfold proofBase at lo;omega)))
    ⟨(shadow_reg (cachePost v) (by decide)).trans ((same.reg .x15).trans ((shadow_reg s (by decide)).symm.trans cr.fast)),
     (shadow_reg (cachePost v) (by decide)).trans ((same.reg .x22).trans ((shadow_reg s (by decide)).symm.trans cr.slow)),
     (shadow_x23 (cachePost v)).trans ((same.reg .x2).trans ((shadow_x23 s).symm.trans cr.used))⟩
    ((shadow_reg (cachePost v) (by decide)).trans ((same.reg .x24).trans (shadow_reg s (r := .x24) (by decide)).symm))
  have chosen_q : (cachePost v).getReg .x3 = bv (chosenAt i.val) := by
    rw [← ix]; exact cache_post_chosen low k same
  apply (emitB o (p := 3234) pp cache_field (by decide) (by decide) (by decide) (by decide) (by decide)
    (low.keep keepq).bytes moved room chosen_q
    (by unfold chosenAt spare;split <;> omega) (by unfold chosenAt spare proofBase;split <;> omega)
    val (local_top o td i (h := 5) (by decide) (by decide))).imp
  rintro z ⟨pz,⟨kz,k10,k27⟩,wz,mz⟩
  exact ⟨pz,keepq.trans kz.keepR,frq.trans ⟨kz.rest,fun x _ h => mz x h⟩,
    cached_cursors low k same kz k10 k27,wz⟩

/-- Height four is written directly to the fast stream. The cached height-five
writer consumes the pending bit count and covers height four's eight-byte overhang. -/
theorem cached_pair (o : Oracle) (td : TD) (i : Index) {w : Nat} {l : List (Nat × Nat × Nat)}
    (hint : CachedPath td o i) (jA : 524288 ≤ ((LENGTH+i.val)/2^4) ^^^ 1 ∧ ((LENGTH+i.val)/2^4) ^^^ 1 < LENGTH/2) :
    StageX 8 128 176 o td (fun s => PreRoot td o i w l (((LENGTH+i.val)/2^4) ^^^ 1) s ∧ Consts s)
      (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s)
      3185 3250 [sibling td o i 4, sibling td o i 5] := by
  intro s b fs pc pre stored stream room extra
  obtain ⟨⟨L,x,hx,row,xa,xb⟩,k⟩ := pre
  have top := local_top o td i (h := 4) (by decide) (by decide)
  rw [sibling_root td o i (h := 4) (by decide) (by decide),
    sibling_root td o i (h := 5) (by decide) (by decide)] at room extra ⊢
  rw [show ∀ (u v : Nat × Digest), fs ++ [u,v] = (fs ++ [u]) ++ [v] from fun _ _ => by simp] at room extra ⊢
  rw [fastEnd_append,fastEnd_append] at extra
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at extra
  refine (root_emitA o td (p := 3185) (r := 48) (j := ((LENGTH+i.val)/2^4) ^^^ 1) pc
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) stream
    ⟨L.low.tag,hx,L.low.bytes,L.low.kind,xa,xb⟩ room.left.left (by omega) jA.1 jA.2
    (by simpa using row 0 (by decide)) (by simpa using row 1 (by decide)) top).bind ?_
  rintro t ⟨pt,kt,wt,mt⟩
  have Lt := L.move kt mt
  have ft : Frame s t := ⟨kt.save.rest,fun x _ h => mt x h⟩
  apply (cached_emit o td i pt Lt.low (k.move ft.rest) Lt.pick (ft.stored stored) hint wt room).imp
  rintro v ⟨pv,kv,fv,base,wv⟩
  have fr := ft.trans fv
  exact ⟨pv,⟨⟨⟨⟨L.pick.env.move fr.rest (kt.trans kv).save.x19,(kt.trans kv).save.x19.trans L.pick.idx⟩,
    (Lt.low.keep kv).bytes,(Lt.low.keep kv).kind⟩,k.move fr.rest⟩,base⟩,fr,wv⟩

end C20B
