import CommitGolfCandidate.S5TreeFrame
import CommitGolfCandidate.RDReads
import CommitGolfCandidate.RungAMemory
import CommitGolfCandidate.RungAHandoff
import CommitGolfCandidate.RDQuery
import CommitGolfCandidate.RDHalf
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 800000
namespace CommitGolfCandidate.RungD.Opener
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open RungA (tdAddress Cover Novisit Cell readEqual savedTD savedSlice)
open S4.Machine (W byte indexBase)
open S4.Open (initial indices)
open Late (Trapdoor nodeAddress rowAddress levelCount unusedSlotAddr Digest slice)
def limit (h : Nat) := if h=0 then LENGTH+2 else levelCount h
theorem bounds {h j : Nat} (bh:h<5) (bj:j<limit h) : tdAddress≤nodeAddress h j ∧ nodeAddress h j+32≤5335159072 := by
  by_cases z:h=0
  · subst h;change j<16777218 at bj;rw [Late.leafAddress];unfold tdAddress;omega
  · rw [limit,if_neg z] at bj
    have end_:=Late.nodeEnd h j (by omega) bj
    have bound:=Late.levelOffset_mono (a:=h+1) (b:=5) (by omega)
    change Late.levelOffset (h+1)≤1040187648 at bound
    exact ⟨by unfold tdAddress nodeAddress;omega,by omega⟩
private theorem above {d : Nat} (pos:0<d) (j : Nat) : 4831842400≤nodeAddress d j := by
  have lo:=Late.levelOffset_mono (a:=1) (b:=d) pos
  change 536870976≤Late.levelOffset d at lo
  unfold nodeAddress;omega
theorem separate {h j d k : Nat} (hl:h<6) (dl:d<6) (hj:j<limit h) (dk:k<limit d) (diff:h≠d ∨ j≠k) :
    RungA.Apart32 (nodeAddress h j) (nodeAddress d k) := by
  by_cases z:h=0 <;> by_cases z':d=0
  · subst h;subst d;unfold RungA.Apart32;rw [Late.leafAddress,Late.leafAddress];omega
  · subst h;change j<16777218 at hj;left;rw [Late.leafAddress];have:=above (by omega : 0<d) k;omega
  · subst d;change k<16777218 at dk;right;rw [Late.leafAddress];have:=above (by omega : 0<h) j;omega
  · rw [limit,if_neg z] at hj;rw [limit,if_neg z'] at dk
    exact S5Machine.distinct_nodes (by omega) (by omega) hj dk diff
structure View (o : Oracle) (td : Trapdoor) (ps : Positions) (C : Cover) (s : MachineState) : Prop where
  valid : ∀ h j,C h j → h<5 ∧ j<limit h
  nodes : ∀ h j,C h j → ∀ m r,Cached 5 o m r td → readBuffer s (nodeAddress h j) 32=Late.node (tree o m r) h j
  frame : ∀ a,a<2^36 → Novisit C a → byte s a=byte (initial td ps) a
theorem View.same {o td ps C s u} (v:View o td ps C s) (mem:u.mem=s.mem) : View o td ps C u :=
  ⟨v.valid,fun h j a m r f=>(R4.readBuffer_of_mem_eq mem _ _).trans (v.nodes h j a m r f),
   fun a b c=>by simpa only [byte,MachineState.getByte,MachineState.getMem,mem] using v.frame a b c⟩
theorem View.equiv {o td ps C D s} (v:View o td ps C s) (e:∀ h j,C h j ↔ D h j) : View o td ps D s :=
  ⟨fun _ _ a=>v.valid _ _ ((e ..).mpr a),fun _ _ a=>v.nodes _ _ ((e ..).mpr a),
   fun a b c=>v.frame _ b (fun h j p=>c _ _ ((e ..).mp p))⟩
theorem View.add {o td ps C s u h j w} (v:View o td ps C s) (hl:h<5) (jl:j<limit h)
    (written:RungA.Stored s u (nodeAddress h j) w)
    (honest:∀ m r,Cached 5 o m r td → w=Late.node (tree o m r) h j) : View o td ps (Cell C h j) u := by
  refine ⟨?_,?_,?_⟩
  · rintro a b (old|⟨rfl,rfl⟩);exact v.valid _ _ old;exact ⟨hl,jl⟩
  · intro a b hit m r f
    by_cases eq:a=h ∧ b=j
    · obtain ⟨rfl,rfl⟩:=eq;exact written.data.trans (honest m r f)
    · have old:=hit.resolve_right eq
      obtain ⟨ha,hb⟩:=v.valid a b old
      have away:=separate (by omega) (by omega) hb jl (by tauto)
      have lim:=bounds ha hb
      exact (readEqual _ _ (fun k bk=>written.outside _ (by omega) (by unfold RungA.Apart32 at away;omega))).trans (v.nodes _ _ old m r f)
  · intro a b c
    exact (written.outside _ b (c h j (Or.inr ⟨rfl,rfl⟩))).trans (v.frame _ b (fun _ _ old=>c _ _ (Or.inl old)))
theorem View.original {o td ps C s} (v:View o td ps C s) (a n : Nat) (lo:tdAddress≤a) (hi:a+n ≤ indexBase)
    (outside:∀ b,b<n → Novisit C (a+b)) : readBuffer s a n=slice td a n :=
  (readEqual _ _ (fun j bj=>v.frame _ (by unfold indexBase at hi;omega) (outside _ bj))).trans (S4.Open.fixed_in td ps a n lo hi)
theorem View.afterLow {o td ps C s} (v:View o td ps C s) (a n : Nat) (lo:5335159072≤a) (hi:a+n ≤ indexBase) :
    readBuffer s a n=slice td a n :=
  v.original _ _ (by unfold tdAddress;omega) hi (fun _ _ h j hit=>Or.inr (by obtain ⟨b,g⟩:=v.valid _ _ hit;have:=bounds b g;omega))
theorem View.gap {o td ps C s} (v:View o td ps C s) (h p k : Nat) (pos:0<h) (gap:Late.Padding h p k) :
    readBuffer s (unusedSlotAddr h p k) 32=slice td (unusedSlotAddr h p k) 32 := by
  apply v.original
  · unfold tdAddress unusedSlotAddr rowAddress;omega
  · have:=Late.padValid _ _ _ gap;unfold Late.rowBase indexBase at *;omega
  · intro b bs d j hit;obtain ⟨dh,dj⟩:=v.valid d j hit
    by_cases z:d=0
    · subst d;change j<16777218 at dj;right;rw [Late.leafAddress]
      have ge:=Late.levelOffset_mono (a:=1) (b:=h) pos
      change 536870976≤Late.levelOffset h at ge
      unfold unusedSlotAddr rowAddress;omega
    · rw [limit,if_neg z] at dj
      have:=Late.node_pad d j h p k (by omega) dj gap;omega
theorem View.index {o td ps C s} (v:View o td ps C s) (n : Nat) (hn:n<ps.card) :
    s.getMem (W (indexBase+8*n))=W (S4.recordIndex ps n).val := by
  let a:=indexBase+8*n
  have b:ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have al:a%8=0:=by dsimp [a,indexBase];omega
  have eq:readBuffer s a 8=readBuffer (initial td ps) a 8:=by
    apply readEqual;intro k bk;apply v.frame
    · dsimp [a,indexBase];omega
    · intro h j c;obtain ⟨hl,jl⟩:=v.valid _ _ c;have:=bounds hl jl;right;dsimp [a,indexBase];omega
  change S4.Machine.wordAt s a=_
  rw [S4.Open.wordExact _ _ al,eq,←S4.Open.wordExact _ _ al]
  exact S4.Open.index_loaded td ps n (by simpa [indices] using hn)
end CommitGolfCandidate.RungD.Opener
