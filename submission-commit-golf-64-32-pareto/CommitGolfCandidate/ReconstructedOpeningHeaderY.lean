import CommitGolfCandidate.ReconstructedOpeningHeader273
import CommitGolfCandidate.ReconstructedOpeningHeaderWrite
import CommitGolfCandidate.ReconstructedOpeningRecordFrame
import CommitGolfCandidate.ReconstructedYOpeningHeaderRun

/-! Y-bin header interface.

The Y opener changes header words 290..344 (digit 14 base 1491, digit 19 base 1677,
`extract14 = (v<<<23)>>>53`, `extract19 = (v<<<22)>>>53`) and the carry words 357..379
(bases swapped).  Words 237..285 are F1's, so `Header237..273` are kept.  The F1 listings
`Header286..336`, `HeaderCarry`, `HeaderValue`, `HeaderHigh`, `HeaderFront`, `HeaderRun`,
`HeaderStream` and `HeaderReady` stay in the tree as models but are not imported: the
worker porting them to the Y words proves `run` below from them.  Its statement does not
mention any listing value. -/

namespace CommitGolfCandidate.Reconstruction.OpeningHeaderY
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 LeafModel OpeningPut OpeningCursor OpeningRowEntry OpeningRowEffect
open OpeningHeaderAddress OpeningHeader OpeningRecordFrame OpeningWordFields
open TwoPermutationPrototype (Memory)
open TwoPermutationPrototype.RV64
open CommitBlocks (addr)
set_option maxRecDepth 24000

structure Constants (m : Memory) : Prop where
  stack1856 : m 8589934262=W 281474976710655
  stack1848 : m 8589934261=W 70368744177663
  stack1840 : m 8589934260=W 17592186044415
  stack1832 : m 8589934259=W 8589934591
  stack1872 : m 8589934264=W 4294967295
  stack1864 : m 8589934263=W 2147483647
  stack1816 : m 8589934257=W 1073741823
  stack1808 : m 8589934256=W 536870911
  stack1800 : m 8589934255=W 2051

theorem initial_constants (trap : CommitStorage.Trapdoor) (ps : Positions) :
    Constants (memoryView (HonestInputs.first trap ps)) := by
  constructor <;> rfl

theorem constants (m : Memory) (trap : CommitStorage.Trapdoor) (ps : Positions)
    (same : Agrees m (memoryView (HonestInputs.first trap ps))) : Constants m := by
  have initial := initial_constants trap ps
  constructor
  · rw [same _ (by decide : stable 8589934262)];exact initial.stack1856
  · rw [same _ (by decide : stable 8589934261)];exact initial.stack1848
  · rw [same _ (by decide : stable 8589934260)];exact initial.stack1840
  · rw [same _ (by decide : stable 8589934259)];exact initial.stack1832
  · rw [same _ (by decide : stable 8589934264)];exact initial.stack1872
  · rw [same _ (by decide : stable 8589934263)];exact initial.stack1864
  · rw [same _ (by decide : stable 8589934257)];exact initial.stack1816
  · rw [same _ (by decide : stable 8589934256)];exact initial.stack1808
  · rw [same _ (by decide : stable 8589934255)];exact initial.stack1800

/-- The 102 header bits: low 64 and high 38 bits of the mixed-radix header value. -/
def fields (n : Nat) : List Wire.Field := [⟨n,64⟩,⟨n >>> 64,38⟩]

/-- Same straight-line length as F1: the Y header keeps every word count. -/
def headerSteps (c : Nat) := 108+(if (c+120)%64=0 then 6 else 12)+31+1+7+OpeningHeaderWrite.steps (c+184)

/-- Registers and stack slots after the Y header (port of F1's `OpeningHeaderReady.inputs`). -/
private theorem inputs (e : Env) (m q : Model) (sp : m.reg .x2=W 68719474016) (setup : Constants m.mem)
    (saved : m.mem OpeningQuery.saveCount=e.count)
    (st : OpeningHeaderLow.Staged (YOpeningHeader.s345 ⟨m,e.index,e.cursor⟩) q (e.cursor+120)) :
    let x : Context := ⟨m,e.index,e.cursor⟩
    Ready24 e (YOpeningHeader.to416 x q) ∧ Stack e (YOpeningHeader.to416 x q).mem := by
  let x : Context := ⟨m,e.index,e.cursor⟩
  have bound := e.room
  have room : (x.cursor+184)/64<capacity := by change (e.cursor+184)/64<capacity;omega
  have z : (YOpeningHeader.to396 x q).reg .x0=0 := rfl
  have restored := OpeningHeaderWrite.saved (YOpeningHeader.to396 x q) (x.cursor+184) room z
  have m9 : (YOpeningHeader.to396 x q).mem 8589934261=m.mem 8589934261 := by
    change (YOpeningHeader.s389 x q).mem _=_
    rw [YOpeningHeader.low_memory x q st,put_frame _ _ _ _ _ (by omega) (Or.inr (by decide))]
    exact YOpeningHeader.front_memory x _ (Or.inl (by decide))
  constructor
  · constructor
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x0 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x2 (by decide)).trans sp
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x8 (by decide)).trans rfl
    · exact restored.1.trans (m9.trans setup.stack1848)
    · exact restored.2
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x22 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x25 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x10 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x7 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x28 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x26 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x20 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x27 (by decide)).trans rfl
    · exact (OpeningHeaderWrite.frame (YOpeningHeader.to396 x q) (x.cursor+184) .x15 (by decide)).trans rfl
  · constructor
    · rw [YOpeningHeader.unchanged x q room st 8589934262 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934262 (Or.inl (by decide))).trans setup.stack1856
    · rw [YOpeningHeader.unchanged x q room st 8589934261 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934261 (Or.inl (by decide))).trans setup.stack1848
    · rw [YOpeningHeader.unchanged x q room st 8589934260 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934260 (Or.inl (by decide))).trans setup.stack1840
    · rw [YOpeningHeader.unchanged x q room st 8589934259 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934259 (Or.inl (by decide))).trans setup.stack1832
    · rw [YOpeningHeader.unchanged x q room st 8589934264 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934264 (Or.inl (by decide))).trans setup.stack1872
    · rw [YOpeningHeader.unchanged x q room st 8589934263 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934263 (Or.inl (by decide))).trans setup.stack1864
    · rw [YOpeningHeader.unchanged x q room st 8589934257 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934257 (Or.inl (by decide))).trans setup.stack1816
    · rw [YOpeningHeader.unchanged x q room st 8589934256 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934256 (Or.inl (by decide))).trans setup.stack1808
    · rw [YOpeningHeader.unchanged x q room st 8589934255 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934255 (Or.inl (by decide))).trans setup.stack1800
    · rw [YOpeningHeader.unchanged x q room st 8589934271 (Or.inr (by decide))]
      exact (YOpeningHeader.front_memory x 8589934271 (Or.inr (by decide))).trans saved
    · rw [YOpeningHeader.unchanged x q room st 8589934269 (Or.inr (by decide))]
      rfl
    · rw [YOpeningHeader.unchanged x q room st 8589934268 (Or.inr (by decide))]
      rfl
    · rw [YOpeningHeader.unchanged x q room st 8589934267 (Or.inr (by decide))]
      rfl
    · rw [YOpeningHeader.unchanged x q room st 8589934266 (Or.inr (by decide))]
      rfl
    · rw [YOpeningHeader.unchanged x q room st 8589934265 (Or.inr (by decide))]
      rfl

/-- **Y stub (W-O).** Header words 237..415 on the Y image.  Port of F1's
`OpeningHeader.run` + `OpeningHeaderReady.inputs/stable_words/unchanged` +
`OpeningHeader.front_memory` + `OpeningHeader.serialized`, with the Y digit bases. -/
theorem run (o : Oracle) (e : Env) (m : Model) (ps : Positions) (trap : CommitStorage.Trapdoor) (ne : 0<ps.card)
    (k : SaltTable.Key) (msg : Message) (stored : CommitStorage.Stored o k msg trap)
    (sp : m.reg .x2=W 68719474016) (setup : Constants m.mem) (saved : m.mem OpeningQuery.saveCount=e.count)
    (heap : Heap m.mem trap ps) (fs : List Wire.Field) (bits : Wire.bits fs=e.cursor+120)
    (before : Serialized m.mem (Wire.pack fs)) (room : (e.cursor+184)/64<capacity)
    (s : MachineState) (pc : s.pc=addr 237) (fits : Fits s (s237 ⟨m,e.index,e.cursor⟩)) :
    ∃ t top, CommitExact.Segment o OpeningStraight.image (headerSteps e.cursor) s t ∧ t.pc=addr 416 ∧
      Fits t top ∧ Ready24 e top ∧ Stack e top.mem ∧ Agrees top.mem m.mem ∧
      (∀ w, outside w → (w<8589934265 ∨ 8589934269<w) → top.mem w=m.mem w) ∧
      Serialized top.mem (Wire.pack (fs++fields (Encoding.recordHeader (LeafTree.tree o k msg) e.index))) := by
  let x : Context := ⟨m,e.index,e.cursor⟩
  obtain ⟨t,q,seg,pc416,fit,st⟩ := YOpeningHeader.run o x room s pc fits
  have next := inputs e m q sp setup saved st
  refine ⟨t,YOpeningHeader.to416 x q,seg,pc416,fit,next.1,next.2,YOpeningHeader.stable_words x q room st,?_,
    YOpeningHeader.serialized x q ps trap ne heap o k msg stored fs bits before room st⟩
  intro w away far
  rw [YOpeningHeader.unchanged x q room st w away]
  exact YOpeningHeader.front_memory x w far

end CommitGolfCandidate.Reconstruction.OpeningHeaderY
