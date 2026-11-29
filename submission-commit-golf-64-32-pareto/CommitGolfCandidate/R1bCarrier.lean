import CommitGolf.Statements

namespace CommitGolfCandidate.R1b.Carry
open CommitGolf
set_option maxRecDepth 8192

def carrier (c : Nat) := if c<768 then 500*(c/6)+349+30*(c%6) else 64029+30*(c-768)
def candidate (a : Nat) := if a<64000 then 6*(a/500)+(a%500-349)/30 else 768+(a-64029)/30
def used (a : Nat) := candidate a<888 ∧ carrier (candidate a)=a
instance (a : Nat) : Decidable (used a) := inferInstanceAs (Decidable (_ ∧ _))
theorem location (c : Nat) (hc : c<888) :
    candidate (carrier c)=c ∧ carrier c<67616 := by
  have bounded : ∀ i : Fin 888, candidate (carrier i.val) = i.val ∧ carrier i.val < 67616 := by decide
  exact bounded ⟨c,hc⟩

theorem usedCarrier (c : Nat) (hc : c<888) : used (carrier c) := by
  unfold used;rw [(location c hc).1];exact ⟨hc,rfl⟩

def group (k p : Nat) := 119*((k+16)/30)+4*((k+16)%30)+p-64
def source (c : Nat) := 30*((c+64)/119)+((c+64)%119)/4-16
def part (c : Nat) := (c+64)%119%4
def pieces (k : Nat) := if (k+16)%30=29 then 3 else 4
theorem groupSpec (k p : Nat) (hk : k<224) (hp : p<pieces k) :
    group k p<888 ∧ source (group k p)=k ∧ part (group k p)=p := by
  have bound : p<4:=by unfold pieces at hp;split at hp <;> omega
  have closed : ∀ i : Fin 224,∀ k : Fin 4,k.val<pieces i.val →
      group i.val k.val<888 ∧ source (group i.val k.val)=i.val ∧ part (group i.val k.val)=k.val := by decide
  exact closed ⟨k,hk⟩ ⟨p,bound⟩ hp

def read (xs : Proof) (j : Nat) : Byte := xs[j]?.getD 0
def chunk (v : Byte) (p : Nat) : Byte := (v >>> (2*p)) &&& 3
/-- Each honest carrier has six payload bits, leaving its upper pair clear. -/
def overlay (v hi : Byte) := v ||| (hi <<< 6)
def lower (v : Byte) := v &&& 63
def upper (v : Byte) := v >>> 6
def packedAt (f : Nat → Byte) (a : Nat) : Byte :=
  if used a then let c:=candidate a; overlay (f a) (chunk (f (67616+source c)) (part c))
  else f a
def packed (xs : Proof) : Proof := (List.range 67616).map (packedAt (read xs))
def restored (f : Nat → Byte) (k : Nat) : Byte :=
  let g p:=upper (f (carrier (group k p)))
  g 0 ||| (g 1 <<< 2) ||| (g 2 <<< 4) ||| (if (k+16)%30=29 then (0 : Byte) else g 3 <<< 6)
def wideAt (f : Nat → Byte) (a : Nat) : Byte :=
  if a<67616 then if used a then lower (f a) else f a else restored f (a-67616)
def wide (xs : Proof) : Proof := (List.range 67840).map (wideAt (read xs))
theorem packed_length (xs : Proof) : (packed xs).length=67616 := by simp [packed]
theorem wide_length (xs : Proof) : (wide xs).length=67840 := by simp [wide]

theorem read_range (f : Nat → Byte) (i n : Nat) (h : i<n) :
    read ((List.range n).map f) i=f i := by
  simp only [read,List.getElem?_map,List.getElem?_range h,Option.map_some,Option.getD_some]
theorem packed_byte (xs : Proof) (a : Nat) (h : a<67616) :
    read (packed xs) a=packedAt (read xs) a := read_range _ _ _ h
theorem wide_byte (xs : Proof) (a : Nat) (h : a<67840) :
    read (wide xs) a=wideAt (read xs) a := read_range _ _ _ h

private theorem lower_overlay (a b : Byte) : lower (overlay a b)=lower a := by unfold lower overlay;apply BitVec.eq_of_getLsbD_eq <;> intro bit bounded <;> interval_cases bit <;> simp (config := {decide := true})
private theorem upper_overlay (a b : Byte) (clear : lower a = a) : upper (overlay a b)=b &&& 3 := by rw [← clear]; unfold upper overlay lower;apply BitVec.eq_of_getLsbD_eq <;> intro bit bounded <;> interval_cases bit <;> simp (config := {decide := true})
private theorem chunk_low (a : Byte) (i : Nat) : chunk a i &&& 3=chunk a i := by
  simp [chunk,BitVec.and_assoc]
private theorem assemble : ∀ a : Byte,chunk a 0 ||| (chunk a 1 <<< 2) ||| (chunk a 2 <<< 4) ||| (chunk a 3 <<< 6)=a := by decide
private theorem assembleFinal : ∀ a : Byte,lower a=a →
    chunk a 0 ||| (chunk a 1 <<< 2) ||| (chunk a 2 <<< 4) ||| 0=a := by decide

structure Canonical (f : Nat→Byte) : Prop where
  spare : ∀ c<888,lower (f (carrier c))=f (carrier c)
  finalByte : ∀ k<224,(k+16)%30=29 → lower (f (67616+k))=f (67616+k)

theorem fragment (f : Nat→Byte) (k p : Nat) (hk : k<224) (hp : p<pieces k) (can : Canonical f) :
    upper (packedAt f (carrier (group k p)))=chunk (f (67616+k)) p := by
  obtain ⟨hc,hs,ht⟩:=groupSpec k p hk hp
  simp only [packedAt,if_pos (usedCarrier _ hc),(location _ hc).1,hs,ht,upper_overlay _ _ (can.spare _ hc),chunk_low]

theorem restore_pack (xs : Proof) (can : Canonical (read xs)) (k : Nat) (hk : k<224) :
    restored (read (packed xs)) k=read xs (67616+k) := by
  have atPart (p : Nat) (hp : p<pieces k) :
      upper (read (packed xs) (carrier (group k p)))=chunk (read xs (67616+k)) p := by
    rw [packed_byte _ _ (location _ (groupSpec _ _ hk hp).1).2,fragment _ _ _ hk hp can]
  unfold restored
  dsimp only
  by_cases last : (k+16)%30=29
  · simp only [if_pos last];rw [atPart 0 (by simp [pieces,last]),atPart 1 (by simp [pieces,last]),atPart 2 (by simp [pieces,last])]
    exact assembleFinal _ (can.finalByte k hk last)
  · simp only [if_neg last];rw [atPart 0 (by simp [pieces,last]),atPart 1 (by simp [pieces,last]),atPart 2 (by simp [pieces,last]),atPart 3 (by simp [pieces,last])]
    exact assemble _

theorem byte_inverse (xs : Proof) (can : Canonical (read xs)) (a : Nat) (h : a<67840) :
    read (wide (packed xs)) a=read xs a := by
  rw [wide_byte _ _ h,wideAt];split
  · rename_i inside;rw [packed_byte _ _ inside,packedAt]
    by_cases yes : used a
    · rw [if_pos yes,if_pos yes,lower_overlay]
      exact yes.2 ▸ can.spare _ yes.1
    · rw [if_neg yes,if_neg yes]
  · rename_i after;rw [restore_pack xs can _ (by omega),show 67616+(a-67616)=a by omega]

theorem inverse (xs : Proof) (len : xs.length=67840) (can : Canonical (read xs)) :
    wide (packed xs)=xs := by
  apply List.ext_getElem
  · rw [wide_length,len]
  · intro i hl hr
    have e:=byte_inverse xs can i (by rw [←len];exact hr)
    simpa only [read,List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr,Option.getD_some] using e


/-- A shorter packed packet borrows two bytes from its absent final frontier digest. -/
def partialSource (f : Nat → Byte) (a : Nat) : Byte :=
  if a=67836 then f 67614 else if a=67837 then f 67615 else f a

def restoredPrefix (f : Nat → Byte) (a : Nat) : Byte :=
  if a=67614 then f 67836 else if a=67615 then f 67837 else f a

def partialPacked (xs : Proof) : Proof :=
  (List.range 67614).map (packedAt (partialSource (read xs)))

@[simp] theorem partialPacked_length (xs : Proof) : (partialPacked xs).length=67614 := by
  simp [partialPacked]

def frontierCount (xs : Proof) : Nat :=
  if xs.length=67616 then 128 else (read xs 67614).toNat

def decodedWide (xs : Proof) : Proof :=
  if xs.length=67615 then (List.range 67840).map (restoredPrefix (read (wide xs))) else wide xs

theorem decodedWide_length (xs : Proof) : (decodedWide xs).length=67840 := by
  unfold decodedWide; split <;> simp [wide_length]

theorem decodedWide_byte (xs : Proof) (i : Nat) (hi : i<67840) :
    read (decodedWide xs) i =
      if xs.length=67615 then restoredPrefix (read (wide xs)) i else read (wide xs) i := by
  unfold decodedWide; split
  · exact read_range _ _ _ hi
  · rfl

def batchEncode (xs : Proof) : Proof :=
  if xs.length ≤ 67616 then xs else if xs.length=67840 then packed xs
  else partialPacked xs ++ [BitVec.ofNat 8 ((xs.length-64000)/30)]

def batchDecode (xs : Proof) : Proof :=
  if xs.length=67616 ∨ xs.length=67615 then
    (decodedWide xs).take (64000+30*frontierCount xs)
  else xs

private theorem retained (c : Nat) (hc : c<888) : carrier c<67614 :=
  (show ∀ i : Fin 888,carrier i.val<67614 by decide) ⟨c,hc⟩

private theorem augmentedCanonical {f : Nat → Byte} (can : Canonical f) :
    Canonical (partialSource f) := by
  constructor
  · intro c hc
    have low:=retained c hc
    simpa only [partialSource,if_neg (show carrier c≠67836 by omega),
      if_neg (show carrier c≠67837 by omega)] using can.spare c hc
  · intro k hk special
    have a : 67616+k≠67836 := by omega
    have b : 67616+k≠67837 := by omega
    simpa only [partialSource,if_neg a,if_neg b] using can.finalByte k hk special

private theorem recoveredByte (f g : Nat → Byte) (can : Canonical f)
    (keptBytes : ∀ a, a<67614 → g a=packedAt f a) (j : Nat)
    (range : j<67614 ∨ 67616≤j ∧ j<67840) : wideAt g j=f j := by
  rcases range with lo|⟨lo,hi⟩
  · simp only [wideAt,if_pos (show j<67616 by omega),keptBytes j lo,packedAt]
    by_cases u : used j
    · rw [if_pos u,if_pos u,lower_overlay]
      exact u.2 ▸ can.spare _ u.1
    · simp [u]
  · rw [wideAt,if_neg (by omega)]
    let k:=j-67616
    have hk : k<224 := by dsimp [k];omega
    have idx : 67616+k=j := by dsimp [k];omega
    have parts (p : Nat) (hp : p<pieces k) :
        upper (g (carrier (group k p)))=chunk (f j) p := by
      rw [keptBytes _ (retained _ (groupSpec _ _ hk hp).1),fragment _ _ _ hk hp can,idx]
    change restored g k=_
    unfold restored;dsimp only
    by_cases last : (k+16)%30=29
    · simp only [if_pos last]
      rw [parts 0 (by simp [pieces,last]),parts 1 (by simp [pieces,last]),parts 2 (by simp [pieces,last])]
      exact assembleFinal _ (idx ▸ can.finalByte k hk last)
    · simp only [if_neg last]
      rw [parts 0 (by simp [pieces,last]),parts 1 (by simp [pieces,last]),parts 2 (by simp [pieces,last]),
        parts 3 (by simp [pieces,last])]
      exact assemble _

private theorem partialInverse (xs : Proof) (tag : Byte) (can : Canonical (read xs))
    (len : xs.length ≤ 67810) (i : Nat) (hi : i<xs.length) :
    let ys:=partialPacked xs++[tag]
    read (decodedWide ys) i=read xs i := by
  let ys:=partialPacked xs++[tag]
  have size : ys.length=67615 := by simp [ys]
  have keptBytes (a : Nat) (ha : a<67614) : read ys a=packedAt (partialSource (read xs)) a := by
    change ((partialPacked xs ++ [tag])[a]?).getD 0=_
    rw [List.getElem?_append_left (show a<(partialPacked xs).length by simpa)]
    exact read_range (packedAt (partialSource (read xs))) a 67614 ha
  have recovered (a : Nat) (h : a<67614 ∨ 67616≤a ∧ a<67840) :
      read (wide ys) a=partialSource (read xs) a := by
    rw [wide_byte _ _ (by omega)]
    exact recoveredByte _ _ (augmentedCanonical can) keptBytes a h
  change read (decodedWide ys) i=_
  rw [decodedWide_byte _ _ (by omega),if_pos size]
  by_cases first : i=67614
  · subst i;rw [restoredPrefix,if_pos rfl,recovered 67836 (by omega)];rfl
  by_cases second : i=67615
  · subst i;rw [restoredPrefix,if_neg (by decide),if_pos rfl,recovered 67837 (by omega)];rfl
  rw [restoredPrefix,if_neg first,if_neg second,recovered i (by omega),partialSource,if_neg (by omega),if_neg (by omega)]

theorem canonical_roundtrip (xs : Proof) (f : Nat) (hf : f≤128)
    (len : xs.length=64000+30*f) (can : Canonical (read xs)) :
    batchDecode (batchEncode xs)=xs := by
  unfold batchEncode
  split
  · rename_i short
    rw [batchDecode,if_neg (by omega)]
  · rename_i long
    split
    · rename_i full
      have size:=packed_length xs
      rw [batchDecode,if_pos (Or.inl size),decodedWide,if_neg (by omega),frontierCount,
        if_pos size,inverse xs full can]
      apply List.take_of_length_le;omega
    · rename_i incomplete
      let tag:=BitVec.ofNat 8 ((xs.length-64000)/30)
      let ys:=partialPacked xs++[tag]
      have size : ys.length=67615 := by simp [ys]
      have count : frontierCount ys=f := by
        have tagNat : tag.toNat=f := by
          dsimp [tag];rw [show (xs.length-64000)/30=f by omega,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        unfold frontierCount
        rw [if_neg (by omega)]
        convert tagNat using 2
        simp [ys,read,List.getElem?_append]
      change batchDecode ys=xs
      rw [batchDecode,if_pos (Or.inr size),count,←len]
      apply List.ext_getElem
      · rw [List.length_take,decodedWide_length,Nat.min_eq_left (by omega)]
      · intro i hi hx
        have e:=partialInverse xs tag can (by omega) i hx
        change read (decodedWide ys) i=_ at e
        simpa only [List.getElem_take,read,List.getElem?_eq_getElem hx,
          List.getElem?_eq_getElem (show i<(decodedWide ys).length by rw [decodedWide_length];omega),Option.getD_some] using e

theorem encoded_bound (xs : Proof) : (batchEncode xs).length≤67616 := by
  unfold batchEncode
  split
  · omega
  · split <;> simp [packed_length]

end CommitGolfCandidate.R1b.Carry
