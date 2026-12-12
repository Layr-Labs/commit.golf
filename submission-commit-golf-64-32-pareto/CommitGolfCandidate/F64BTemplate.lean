import CommitGolfCandidate.F64BImage
import CommitGolfCandidate.F64Group
import CommitGolfCandidate.TwoPermutationPackedLeafFetch

set_option Elab.async false
set_option maxRecDepth 16384
namespace CommitGolfCandidate.F64.BSites
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64

attribute [local irreducible] ArtifactEncoding.decode

def groupStart (g : Nat) := 116824+197*g+g/32
def template : Array (BitVec 32) := #[
  0x002b8533,
  0x060b0613,
  0x00000073,
  0xe7050513,
  0x040b0613,
  0x00000073,
  0x040b0513,
  0x00000073,
  0x00061f23,
  0x001b8533,
  0x000b0613,
  0x00000073,
  0x19050513,
  0x020b0613,
  0x00000073,
  0x000b0513,
  0x00000073,
  0x00061f23,
  0x020b0513,
  0x00000073,
  0x00061f23,
  0x019b8533,
  0x0e0b0613,
  0x00000073,
  0xe7050513,
  0x0c0b0613,
  0x00000073,
  0x0c0b0513,
  0x00000073,
  0x00061f23,
  0x01ab8533,
  0x100b0613,
  0x00000073,
  0xe7050513,
  0x0e0b0613,
  0x00000073,
  0x0e0b0513,
  0x00000073,
  0x00061f23,
  0x0c0b0513,
  0x000b0613,
  0x00000073,
  0x00061f23,
  0x000b0513,
  0x00000073,
  0x00061f23,
  0x00fb8533,
  0x080b0613,
  0x00000073,
  0xe7050513,
  0x060b0613,
  0x00000073,
  0x060b0513,
  0x00000073,
  0x00061f23,
  0x00eb8533,
  0x020b0613,
  0x00000073,
  0x19050513,
  0x040b0613,
  0x00000073,
  0x020b0513,
  0x00000073,
  0x00061f23,
  0x040b0513,
  0x00000073,
  0x00061f23,
  0x003b8533,
  0x100b0613,
  0x00000073,
  0xe7050513,
  0x0e0b0613,
  0x00000073,
  0x0e0b0513,
  0x00000073,
  0x00061f23,
  0x004b8533,
  0x120b0613,
  0x00000073,
  0xe7050513,
  0x100b0613,
  0x00000073,
  0x100b0513,
  0x00000073,
  0x00061f23,
  0x0e0b0513,
  0x020b0613,
  0x00000073,
  0x00061f23,
  0x020b0513,
  0x00000073,
  0x00061f23,
  0x000b0513,
  0x00000073,
  0x00061f23,
  0x1b8b8513,
  0x160b0613,
  0x00000073,
  0xe7050513,
  0x140b0613,
  0x00000073,
  0x140b0513,
  0x00000073,
  0x00061f23,
  0xd08b8513,
  0x100b0613,
  0x00000073,
  0x19050513,
  0x120b0613,
  0x00000073,
  0x100b0513,
  0x00000073,
  0x00061f23,
  0x120b0513,
  0x00000073,
  0x00061f23,
  0x858b8513,
  0x100b0613,
  0x00000073,
  0xe7050513,
  0x0e0b0613,
  0x00000073,
  0x0e0b0513,
  0x00000073,
  0x00061f23,
  0x9e8b8513,
  0x1a0b0613,
  0x00000073,
  0x19050513,
  0x1c0b0613,
  0x00000073,
  0x1a0b0513,
  0x100b0613,
  0x00000073,
  0x00061f23,
  0x0e0b0513,
  0x00000073,
  0x00061f23,
  0x100b0513,
  0x00000073,
  0x00061f23,
  0x018b8533,
  0x180b0613,
  0x00000073,
  0xe7050513,
  0x160b0613,
  0x00000073,
  0x160b0513,
  0x00000073,
  0x00061f23,
  0x013b8533,
  0x120b0613,
  0x00000073,
  0x19050513,
  0x140b0613,
  0x00000073,
  0x120b0513,
  0x00000073,
  0x00061f23,
  0x140b0513,
  0x00000073,
  0x00061f23,
  0x4d8b8513,
  0x200b0613,
  0x00000073,
  0xe7050513,
  0x1e0b0613,
  0x00000073,
  0x1e0b0513,
  0x00000073,
  0x00061f23,
  0x7f8b8513,
  0x220b0613,
  0x00000073,
  0xe7050513,
  0x200b0613,
  0x00000073,
  0x200b0513,
  0x00000073,
  0x00061f23,
  0x1e0b0513,
  0x120b0613,
  0x00000073,
  0x00061f23,
  0x120b0513,
  0x00000073,
  0x00061f23,
  0x100b0513,
  0x000b0613,
  0x00000073,
  0x00061f23,
  0x000b0513,
  0x00000073,
  0x01c65383,
  0x01b3f3b3,
  0x00762e23]

def rowOffset : Array Nat := #[0,3,6,9,12,15,18,21,24,27,30,33,36,39,43,46,49,52,55,58,61,64,67,70,73,76,79,82,85,89,92,95,98,101,104,107,110,113,116,119,122,125,128,131,135,138,141,144,147,150,153,156,159,162,165,168,171,174,177,180,184,187,191]

def opWord (lane j : Nat) : BitVec 32 :=
  let w := template[j]?.getD 0
  if (w &&& 0x000f807f) = 0x000b0013 then
    w + BitVec.ofNat 32 (2^20*32*lane)
  else w

def actual (n : Nat) := if hn : n < 262071 then F64BImage.commitCode.get 32 ⟨n,hn⟩ else 0

def groupOK (g : Nat) : Prop := ∀ k : Fin 196,
  actual (groupStart g + k.val) = opWord (g%32) k.val

instance (g : Nat) : Decidable (groupOK g) := by unfold groupOK; infer_instance

def site (n : Nat) (st : MachineState) := st.pc=BitVec.ofNat 64 (4096+4*n)

theorem fetchedAt {size n : Nat} (packed : ArtifactEncoding.Packed size) (im : Image)
    (hc : im.code = ArtifactEncoding.decode 32 packed)
    (hn : n<size) (st : MachineState) (atPC : site n st) (bound : size ≤ 2^32) :
    fetch im st = decodeInstruction (packed.get 32 ⟨n,hn⟩) := by
  have addr : st.pc.toNat=4096+4*n := by
    rw [atPC, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have len : n < im.code.length := by rw [hc,ArtifactEncoding.length_decode];exact hn
  have get : im.code[n]? = some (packed.get 32 ⟨n,hn⟩) := by
    rw [List.getElem?_eq_getElem len,←List.getD_eq_getElem _ _ len,hc,ArtifactEncoding.getD_decode]
  rw [fetch,addr,if_pos (by omega),show (4096+4*n-4096)/4=n by omega,get]

theorem fetched {n : Nat} (hn : n<262071) {st : MachineState} (atPC : site n st) :
    fetch (F64BImage.submission.image .commit) st=decodeInstruction (actual n) := by
  rw [actual,dif_pos hn]
  have hc : (F64BImage.submission.image .commit).code = ArtifactEncoding.decode 32 F64BImage.commitCode := rfl
  exact fetchedAt F64BImage.commitCode (F64BImage.submission.image .commit) hc hn st atPC (by decide)

end CommitGolfCandidate.F64.BSites
