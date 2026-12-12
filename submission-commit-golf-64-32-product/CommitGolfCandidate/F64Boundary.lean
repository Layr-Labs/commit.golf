import CommitGolfCandidate.F64Group

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Sampling

inductive Rung where | B | C deriving DecidableEq

def Rung.cut : Rung → Nat | .B => 142047 | .C => 131775
def Rung.setup : Rung → Nat | .B => 20 | .C => 19
def Rung.rebuildStart : Rung → Nat | .B => 12697 | .C => 353
def Rung.inverseStart : Rung → Nat | .B => 12626 | .C => 283
def Rung.cutSteps (g : Rung) := g.setup + 2048*(match g with | .B => 131747 | .C => 131756)-1
def Rung.cutCycles (g : Rung) := g.setup + 2048*(match g with | .B => 614179 | .C => 614188)-1
abbrev cutCalls : Nat := 83623936
abbrev tdBase : Nat := 4294971424
abbrev rootBase : Nat := 4294971392
abbrev pc (word : Nat) := BitVec.ofNat 64 (4096+4*word)

/-- The real macroblock boundary, before either upper program runs. -/
structure BottomPost (g : Rung) (r : Reference) (o : Oracle) (m : Message)
    (salts : CompleteSaltTape) (st : MachineState) : Prop where
  next : st.pc = pc g.cut
  rootPtr : st.getReg .x8 = 4294971392
  tdPtr : st.getReg .x9 = 4294971424
  selector : st.getReg .x5 = 0
  size : st.getReg .x11 = 64
  kind : st.getReg .x13 = 0
  mask : st.getReg .x27 = 16383
  complete : ∀ j < 2^18, readBuffer st (tdBase + 32*(2^18+j)) 32 = heap r o m salts (2^18+j)
  replies : ∀ i : Index, readBuffer st (tdBase + replyOffset + 200*i.val) 200 = reply o m salts i
  zero : ∀ a, a < tdBytes →
    (a < 32*2^18 ∨ (32*(2^19+17) ≤ a ∧ a < replyOffset) ∨ replyOffset+200*LENGTH ≤ a) →
    readBuffer st (tdBase+a) 1 = 0

noncomputable def pairDraws : ProbComp (List (List PairWord)) :=
  (List.range 2048).mapM fun _ => (List.range 4096).mapM fun _ => ($ᵗ PairWord)

def GoodDraws (w : List (List PairWord)) : Prop :=
  w.length=2048 ∧ ∀ xs∈w, xs.length=4096

/-- A deterministic cut state for each exact sequence of pair words. The run
equation keeps the independently counted calls as well as the charged execution. -/
structure BottomLaw (g : Rung) (r : Reference) (s : Submission) where
  state : Oracle → Message → List (List PairWord) → MachineState
  post : ∀ o m w, GoodDraws w → BottomPost g r o m (pairedSaltTape w.flatten) (state o m w)
  run : ∀ (o : Oracle) (m : Message) (fuel : Nat),
    o.run (execute (s.image .commit) (g.cutSteps+fuel) (s.initialState .commit m) true) =
      (do let w ← pairDraws
          let (e,n) ← o.run (execute (s.image .commit) fuel (state o m w) true)
          pure (e.charge g.cutCycles cutCalls,n+cutCalls))

def rawLeaf {w : Nat} (td : BitVec w) (j : Nat) : BitVec 256 :=
  let y := slice td (replyOffset+200*j) 200
  if j%2=0 then y.extractLsb' 1344 256 else y.extractLsb' 0 256

/-- At the inverse-prepass entry, the entire machine memory outside the selected
internal slots is framed. The slots may overlap in successive iterations. -/
structure Rebuilt (rung : Rung) (parent : Nat → BitVec 256 → BitVec 256 → BitVec 256)
    (ps : Positions) (pre post : MachineState) : Prop where
  next : post.pc = pc rung.inverseStart
  nodes : ∀ h j, selected ps h j →
    readBuffer post (tdBase+32*(LENGTH/2^h+j)) 32 =
      node parent (rawLeaf (readBuffer pre tdBase tdBytes)) h j
  frame : ∀ a, a < 2^36 →
    (∀ h j, selected ps h j →
      a < tdBase+32*(LENGTH/2^h+j) ∨ tdBase+32*(LENGTH/2^h+j+1) ≤ a) →
    post.getByte (BitVec.ofNat 64 a) = pre.getByte (BitVec.ofNat 64 a)
  kept : ∀ q : Reg, q ∉ [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x17,.x28,.x29,.x30,.x31] →
    post.getReg q = pre.getReg q

def Rung.l2Bits : Rung → Nat | .B => 240 | .C => 248

def parent (g : Rung) (H : Compression) (h : Nat) (left right : BitVec 256) : BitVec 256 :=
  let v := H (right ++ left)
  if h=1 then v
  else if h=2 ∧ g=.C then 0#8 ++ v.extractLsb' 0 248
  else if h=6 then 0#18 ++ v.extractLsb' 0 238
  else 0#16 ++ v.extractLsb' 0 240

structure RebuildEntry (g : Rung) (ps : Positions) (st : MachineState) : Prop where
  next : st.pc = pc g.rebuildStart
  count : st.getReg .x16 = BitVec.ofNat 64 ps.card
  nonempty : 0 < ps.card
  idx : st.getReg (if g=.B then .x8 else .x9) = 8187289632
  td : st.getReg (if g=.B then .x9 else .x8) = 4294971424
  sorted : ∀ j (hj : j < (ps.sort (· ≤ ·)).length),
    readBuffer st (8187289632+8*j) 8 = BitVec.ofNat 64 (ps.sort (· ≤ ·))[j].val

structure RebuildLaw (g : Rung) (im : Image) where
  finish : Oracle → Positions → MachineState → MachineState
  post : ∀ o ps pre, RebuildEntry g ps pre →
    Rebuilt g (parent g o.compression) ps pre (finish o ps pre)
  run : ∀ (o : Oracle) ps pre fuel, RebuildEntry g ps pre →
    o.run (execute im ((11+249*ps.card)+fuel) pre true) =
      (do let (e,n) ← o.run (execute im fuel (finish o ps pre) true)
          pure (e.charge (11+686*ps.card) (62*ps.card), n+62*ps.card))

theorem rebuiltLeaves {w r o m salts} {td : BitVec w} (h : Stored r o m salts td) (i : Index) :
    rawLeaf td i.val = c3pDigestWindow i (reply o m salts i) := by
  unfold rawLeaf
  rw [h.replies i]
  rfl

theorem publicCallsParts (ps : Positions) :
    62*ps.card + ps.card = publicCalls ps := by unfold publicCalls; omega

theorem noPartial (j : Fin (2^18)) : 64*j.val+63 < LENGTH := by
  have hj := j.isLt
  change 64*j.val+63 < 16777216
  omega

end CommitGolfCandidate.F64
