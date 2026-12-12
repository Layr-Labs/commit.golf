import CommitGolfCandidate.D2Ghost
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 950000
namespace CommitGolfCandidate.RungD.Stream
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Chained (Output Height storeReply parentQueries calls)
open S5Machine (tagStore tagWord srcAddr dstAddr count TreeState physicalChild)
open S4.Machine (W)
theorem pending_cell {d p : Nat} (pos:0<p) :
    floorAt d (p-1)+64=floorAt d p+(if p%2=0 then 0 else 32) := by
  unfold floorAt;split <;> omega
private theorem pending_outside {f d p v i} (away:8*i<floorAt d p) :
    pending f d p v i=f i := by
  by_cases start:p=0
  · simp [pending,start]
  · rw [pending,if_neg start,put,pending_cell (by omega : 0<p),if_neg (by split <;> omega)]
theorem sourceBlock {o base salt d p s g last} (cut:S5Machine.chained d) (hp:p<count d)
    (old:TreeState o.compression base salt d.val g) (state:Models s (pending (words g) d.val p last)) :
    o.compression (readBuffer (tagStore s (srcAddr d p) (tagWord d 0)) (srcAddr d p) 96)=reply o d p g 0 := by
  have sep:=(range d p cut hp).1
  have lim:=S5Machine.buffers hp
  have comp (a n : Nat) (lo:srcAddr d p≤a) (hi:a+n≤srcAddr d p+96) : readBuffer s a n=readBuffer g a n :=
    state.read a n (hi.trans lim.1) (Models.start g) (fun _ _ b=>pending_outside (by omega))
  have pad:=S5Machine.gap_pad hp (by unfold S5Machine.chained at cut;omega)
  have high:= (old.pads _ _ _ pad).1
  change readBuffer g (srcAddr d p+72) 24=0 at high
  have val:=S5Machine.tagged_input s (srcAddr d p) _ _ (tagWord d 0) lim.2.1 lim.1
    (comp _ 32 le_rfl (by omega)) (comp _ 32 (by omega) (by omega)) ((comp _ 24 (by omega) (by omega)).trans high)
  rw [val,S5Machine.parentBlock_first _ _ _ cut]
  unfold reply;change o.compression _=o.compression _
  apply congrArg o.compression;unfold physicalChild S5Machine.unusedSlotAddr;dsimp only [parentQueries,List.getLastD_cons,List.getLastD_nil]
  simp [srcAddr,Nat.mul_zero,Nat.add_zero] <;> rfl
def rawWords (f : Words) (b : Nat) (v : Output) (tag : Option Word) :=
  match tag with | none=>digest f b v | some z=>put (digest f b v) (b+64) z
theorem firstWords (d : Height) (p : Nat) (g : MachineState) (last : Word) (v : Output) (cut:S5Machine.chained d)
    (hp:p<count d) (empty:Fresh (words g) (floorAt d.val p)) :
    let a:=srcAddr d p;let b:=floorAt d.val p;let tagged0:=put (pending (words g) d.val p last) (a+64) (tagWord d 0)
    let first:=digest tagged0 b v
    (if p%2=1 then put first (b+32) 0 else first)=rawWords (tagged d p g) b v none := by
  intro a b tagged0 first
  have sep:a+96≤b:=(range d p cut hp).1
  have fit:b+96≤Ceiling:=(range d p cut hp).2.1
  by_cases hit:p=0
  · subst p;rfl
  · have edge:=pending_cell (d:=d.val) (by omega : 0<p)
    change floorAt d (p-1)+64=b+(if p%2=0 then 0 else 32) at edge
    by_cases odd:p%2=1
    · have ne:p%2≠0:=by omega
      rw [if_pos odd];rw [if_neg ne] at edge
      funext i
      change put (digest (put (pending (words g) d p last) (a+64) (tagWord d 0)) b v) (b+32) 0 i=digest (put (words g) (a+64) (tagWord d 0)) b v i
      simp only [pending,if_neg hit,edge,put,digest]
      by_cases atGap:8*i=b+32
      · have notTag:8*i≠a+64:=by omega
        have outside:¬(b≤8*i ∧ 8*i<b+32):=by omega
        simp only [if_pos atGap,if_neg notTag,if_neg outside]
        exact (empty i (by omega) (by omega)).symm
      · simp only [if_neg atGap]
    · have even:p%2=0:=by omega
      rw [if_neg odd];rw [if_pos even,Nat.add_zero] at edge
      funext i
      change digest (put (pending (words g) d p last) (a+64) (tagWord d 0)) b v i=digest (put (words g) (a+64) (tagWord d 0)) b v i
      simp only [pending,if_neg hit,edge,put,digest]
      by_cases inside:b≤8*i ∧ 8*i<b+32
      · simp only [if_pos inside]
      · simp only [Nat.add_zero,if_neg inside,if_neg (by omega : ¬8*i=b)]
theorem nextWords {f b last} (v w : Output) (tag : Word) :
    digest (put (rawWords f b v last) (b+64) tag) b w=rawWords f b w (some tag) := by
  funext i;cases last <;> simp only [rawWords,put,digest] <;> split_ifs <;> first | rfl | (exfalso;omega)
theorem rawAnswer {s f b v tag} (model:Models s (rawWords f b v tag)) (al:b%8=0) (fit:b+32≤2^36) :
    readBuffer s b 32=v := by
  cases tag with
  | none=>exact model.digestRead al fit
  | some tag=>
    let u:=S5Machine.store s b v
    have eq:readBuffer s b 32=readBuffer u b 32:=by
      refine Models.read b 32 fit model ((Models.start s).reply b v al fit) ?_
      intro i lo hi
      have inside:b≤8*i ∧ 8*i<b+32:=by omega
      simp only [rawWords,put,digest,if_neg (by omega : ¬8*i=b+64),if_pos inside]
    exact eq.trans (S5Machine.store_read ..)
theorem continuationBlock {s f b v prior} (d : Height) (j : Fin 15) (model:Models s (rawWords f b v prior))
    (al:b%8=0) (fit:b+96≤Ceiling) (fresh:Fresh f b) :
    readBuffer (tagStore s b (tagWord d ⟨j.val+1,by omega⟩)) b 96=Chained.encodeNext d (j.val+1) v := by
  have lim:b+96≤2^36:=fit.trans (by decide)
  have zeros (a n : Nat) (al':a%8=0) (lo:b+32≤a) (hi:a+n≤b+96) (apart:a+n≤b+64 ∨ b+72≤a) :
      readBuffer s a n=0:=by
    apply model.zero _ _ (hi.trans lim)
    intro i l h
    have z:=fresh i (by omega) (by omega)
    cases prior <;> simp only [rawWords,put,digest,if_neg (by omega : ¬(b≤8*i ∧ 8*i<b+32)),if_neg (by omega : ¬8*i=b+64),z]
  exact (S5Machine.tagged_input s b v 0 _ al lim (rawAnswer model al (by omega))
      (zeros _ 32 (by omega) le_rfl (by omega) (Or.inl (by omega))) (zeros _ 24 (by omega) (by omega) (by omega) (Or.inr le_rfl))).trans
    (S5Machine.parentBlock_next d j v)
theorem reply_next (o : Oracle) (d : Height) (cut:S5Machine.chained d) (p j : Nat) (g : MachineState) :
    reply o d p g (j+1)=o.compression (Chained.encodeNext d (j+1) (reply o d p g j)) := by
  have same:Chained.workClass d=d:=if_pos cut
  simp only [reply,parentQueries,List.getLastD_concat,same] <;> rfl
end CommitGolfCandidate.RungD.Stream
