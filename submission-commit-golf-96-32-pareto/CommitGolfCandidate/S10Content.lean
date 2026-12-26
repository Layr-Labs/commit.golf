import CommitGolfCandidate.S10Tape
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4 (radix rowCount width span nodeIndex childPos layerOffset)
open Machine (W Safe indexBase)
open Late (Levels SaltTape)

structure Storage (td : Trapdoor) (tree : Levels) (salt : SaltTape) : Prop where
  nodes : ∀ h,h≤16 → ∀ j,j<radix h*rowCount h → slice td (storeAddr h j) 32=Late.node tree h j
  salts : ∀ i : Index,slice td (sharedSaltAddr i.val) 24=salt i

theorem indexInside (i : Index) (h : Nat) : nodeIndex i.val h<width h := by
  have pos : 0<span h:=by cases h <;> simp [span] <;> positivity
  unfold nodeIndex width
  exact (Nat.div_lt_iff_lt_mul pos).mpr (by
    have bound:=i.isLt
    have all:=Nat.mod_add_div (LENGTH+span h-1) (span h)
    have rem:=Nat.mod_lt (LENGTH+span h-1) pos
    rw [Nat.mul_comm];omega)

theorem nodeRow (h p k : Nat) (bk : k<radix h) :
    S4.nodeAddr h (radix h*p+k)=rowAddress h p+32*k := by
  unfold S4.nodeAddr S4.slotOffset rowAddress tdBase
  have pos : 0<radix h:=by unfold radix;split <;> decide
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt bk,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bk];omega

theorem targetBounds (i : Index) (q : Nat) (bq : q<17) :
    tdBase ≤ targetAddr i q ∧ targetAddr i q+32 ≤ indexBase ∧ targetAddr i q%8=0 := by
  by_cases z:q=0
  · subst q;have hi:=i.isLt;change i.val<16777216 at hi
    change tdBase ≤ sharedSaltAddr i.val ∧ sharedSaltAddr i.val+32 ≤ indexBase ∧ sharedSaltAddr i.val%8=0
    unfold sharedSaltAddr rowBase tdBase indexBase;omega
  by_cases bottom:q<3
  · have hi:=i.isLt;change i.val<16777216 at hi
    rw [targetAddr,if_neg z,if_pos bottom]
    have e : q-2=0:=by omega
    have j : peerIndex i q<16777218:=by
      unfold peerIndex peerLane;rw [e];simp only [radix,ite_true,nodeIndex,span,childPos];omega
    unfold leafAddr rowBase tdBase indexBase;omega
  · let h:=q-2
    have hrow : nodeIndex i.val (h+1)<rowCount h:=by rw [S4.row_width ⟨h,by unfold h;omega⟩];exact indexInside i _
    have pos : 0<radix h ∧ radix h≤3:=by unfold radix;split <;> decide
    have bk : peerLane i q<radix h:=Nat.mod_lt _ pos.1
    have cap:=S4.addressValid ⟨h,by unfold h;omega⟩
    change 4294971424+layerOffset h+96*rowCount h≤5905584160 at cap
    rw [targetAddr,if_neg z,if_neg bottom];change tdBase ≤ rowAddress h _+32*_ ∧ rowAddress h _+32*_+32 ≤ indexBase ∧ (rowAddress h _+32*_)%8=0
    have aligned : layerOffset h%8=0:=by induction h with | zero=>rfl | succ h ih=>rw [layerOffset];omega
    change tdBase≤rowAddress h (nodeIndex i.val (h+1))+32*peerLane i q ∧ rowAddress h (nodeIndex i.val (h+1))+32*peerLane i q+32 ≤ indexBase ∧ (rowAddress h (nodeIndex i.val (h+1))+32*peerLane i q)%8=0
    unfold rowAddress tdBase indexBase;omega

theorem fieldWidthFacts (q : Nat) (h : q<17) : 0<widthAt q ∧ widthAt q≤256 ∧
    offsetAt q+widthAt q≤4023 ∧ (q=0 → widthAt q=192) :=
  (show ∀ k : Fin 17,0<widthAt k ∧ widthAt k≤256 ∧ offsetAt k+widthAt k≤4023 ∧ (k.val=0 → widthAt k=192) by decide) ⟨q,h⟩

private theorem equality (v : Word) {s : MachineState} (a len j b : Nat) (al : a%8=0)
    (word : s.getMem (W (a+8*j))=v) (bound : 8*j+8≤len) (bb : b<64) :
    v.getLsbD b=(readBuffer s a len).getLsbD (64*j+b) := by
  rw [←word,wordExact _ _ (by omega),←read_buffer_slice s a len (8*j) 8 bound]
  simp only [BitVec.getLsbD_extractLsb',show b<8*8 by omega,decide_true,Bool.true_and]
  congr 1;omega

private theorem peerNode (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape)
    (stored : Storage td tree salt) (s : MachineState) (src : Sources td ps s)
    (i : Index) (q : Nat) (bq : q<17) (j b : Nat) (bj : j<(widthAt q+63)/64)
    (bb : b<64) (z : q≠0) :
    (s.getMem (W (targetAddr i q+8*j))).getLsbD b=(bitValue tree salt i q).testBit (64*j+b) := by
  obtain ⟨lo,hi,al⟩:=targetBounds i q bq
  have sz:=fieldWidthFacts q bq
  · let d:=q-2
    have pos : 0<radix d:=by unfold radix;split <;> decide
    have k : peerLane i q<radix d:=Nat.mod_lt _ pos
    have p : nodeIndex i.val (d+1)<rowCount d:=by rw [S4.row_width ⟨d,by unfold d;omega⟩];exact indexInside i _
    have jbound : peerIndex i q<radix d*rowCount d:=by
      change radix d*nodeIndex i.val (d+1)+peerLane i q<_
      have:=Nat.mul_le_mul_left (radix d) (show nodeIndex i.val (d+1)+1≤rowCount d by omega)
      rw [Nat.mul_add,Nat.mul_one] at this;omega
    have addr : storeAddr d (peerIndex i q)=targetAddr i q:=by
      by_cases bottom:q<3
      · rw [targetAddr,if_neg z,if_pos bottom,storeAddr,if_pos (by dsimp [d];omega)]
      · rw [targetAddr,if_neg z,if_neg bottom,storeAddr,if_neg (by dsimp [d];omega)];exact nodeRow _ _ _ k
    have h:=equality _ (s:=s) (targetAddr i q) 32 j b al rfl (by omega) (by omega)
    rw [src.fixed _ _ lo hi,←addr,stored.nodes d (by dsimp [d];omega) _ jbound] at h
    rw [addr] at h
    simpa only [bitValue,if_neg z,BitVec.testBit_toNat] using h

theorem peerData (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape)
    (stored : Storage td tree salt) (s : MachineState) (src : Sources td ps s)
    (i : Index) (q : Nat) (bq : q<17) (j b : Nat) (bj : j<(widthAt q+63)/64)
    (bb : b<min 64 (widthAt q-64*j)) :
    (s.getMem (W (targetAddr i q+8*j))).getLsbD b=(bitValue tree salt i q).testBit (64*j+b) := by
  obtain ⟨lo,hi,al⟩:=targetBounds i q bq
  have sz:=fieldWidthFacts q bq
  by_cases z:q=0
  · subst q
    have h:=equality _ (s:=s) (targetAddr i 0) 24 j b al rfl (by change j<(192+63)/64 at bj;omega) (by omega)
    rw [src.fixed _ _ lo (by omega)] at h
    change _ = (slice td (sharedSaltAddr i.val) 24).getLsbD _ at h
    rw [stored.salts] at h;exact h
  · exact peerNode td ps tree salt stored s src i q bq j b bj (by omega) z

def Masked (tree : Levels) (salt : SaltTape) (ps : Positions) : Prop :=
  ∀ r,r<128 → ∀ q,q<17 → ∀ k,widthAt q≤k → (bitValue tree salt (recordIndex ps r) q).testBit k=false

theorem peerHigh (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape)
    (stored : Storage td tree salt) (s : MachineState) (src : Sources td ps s)
    (i : Index) (q : Nat) (bq : q<17) (j b : Nat) (bj : j<(widthAt q+63)/64)
    (lo : min 64 (widthAt q-64*j)≤b) (bb : b<64)
    (mask : ∀ k,widthAt q≤k → (bitValue tree salt i q).testBit k=false) :
    (s.getMem (W (targetAddr i q+8*j))).getLsbD b=false := by
  by_cases z:q=0
  · subst q;change j<(192+63)/64 at bj;change min 64 (192-64*j)≤b at lo;omega
  · rw [peerNode td ps tree salt stored s src i q bq j b bj bb z];exact mask _ (by omega)

def capIndex (p tag : Nat) := if tag=0 then p else 2*p+(if tag=1 then 1 else 0)
def capLevel (tag : Nat) := if tag=0 then 16 else 15
theorem capGeometry (p tag : Nat) (bp : p<171) (bt : tag<4) :
    let h:=capLevel tag;let j:=capIndex p tag;let a:=capAddr p tag
    j<radix h*rowCount h ∧ a=storeAddr h j ∧ tdBase ≤ a ∧ a+32 ≤ indexBase ∧ a%8=0 :=
  (show ∀ i : Fin 171,∀ k : Fin 4,
    let h:=capLevel k;let j:=capIndex i k;let a:=capAddr i k
    j<radix h*rowCount h ∧ a=storeAddr h j ∧ tdBase ≤ a ∧ a+32 ≤ indexBase ∧ a%8=0 by decide +kernel) ⟨p,bp⟩ ⟨tag,bt⟩

theorem capData (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (stored : Storage td tree salt)
    (s : MachineState) (src : Sources td ps s) (p tag j b : Nat) (bp : p<171) (bt : tag<4) (bj : j<4) (bb : b<64) :
    (s.getMem (W (capAddr p tag+8*j))).getLsbD b=(Late.node tree (capLevel tag) (capIndex p tag)).getLsbD (64*j+b) := by
  obtain ⟨lim,addr,lo,hi,al⟩:=capGeometry p tag bp bt
  have h:=equality _ (s:=s) (capAddr p tag) 32 j b al rfl (by omega) bb
  rw [src.fixed _ _ lo hi,addr,stored.nodes _ (by unfold capLevel;split <;> decide) _ lim] at h;rw [←addr] at h;exact h
def CapMasked (tree : Levels) (ps : Positions) : Prop :=
  ∀ p,p<171 → ∀ k,231≤k → (S5.slot tree (indices ps) p).2.testBit k=false
def Good (tree : Levels) (salt : SaltTape) (ps : Positions) : Prop := Masked tree salt ps ∧ CapMasked tree ps
end CommitGolfCandidate.S10
