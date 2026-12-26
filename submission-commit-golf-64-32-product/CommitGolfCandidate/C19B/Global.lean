import CommitGolfCandidate.C19B.Tile
import CommitGolfCandidate.C19B.PeriodicG
import CommitGolfCandidate.C19B.GroupEnvs

/-! Lane 26: the commitment tile region as four global passes over all 2^24 leaves
(P1 compressions, salt draws, permutation pairs, 64-leaf groups). Each pass is a loop of
2048 iterations over an 8192-leaf (two-tile) body closed by `BEQ; JAL`. `t` is the tile
index of the first tile of an iteration. -/
namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def lift (f : F) : F := bumpT (fixI 0 f)
def lift2 (f : F) : F := bumpT (bumpT (fixI 0 f))
def lift4 (f : F) : F := bumpT (bumpT (bumpT (bumpT (fixI 0 f))))
def lift8 (f : F) : F := lift4 (lift4 f)
def fix00 (f : F) : F := ⟨f.b,0,0⟩

theorem lift_ok (t : Nat) : substF t 0 lift (t+1) 0 :=
  fun f => (bumpT_ok t 0 (fixI 0 f)).trans (fixI_ok (t+1) 0 0 f)

theorem lift2_ok (t : Nat) : substF t 0 lift2 (t+2) 0 :=
  fun f => (bumpT_ok t 0 _).trans ((bumpT_ok (t+1) 0 _).trans (fixI_ok (t+2) 0 0 f))

theorem lift4_ok (t : Nat) : substF t 0 lift4 (t+4) 0 :=
  fun f => (bumpT_ok t 0 _).trans ((bumpT_ok (t+1) 0 _).trans ((bumpT_ok (t+2) 0 _).trans
    ((bumpT_ok (t+3) 0 _).trans (fixI_ok (t+4) 0 0 f))))

theorem lift8_ok (t : Nat) : substF t 0 lift8 (t+8) 0 :=
  fun f => (lift4_ok t (lift4 f)).trans (lift4_ok (t+4) f)

theorem fix00_ok (t i : Nat) : substF t i fix00 0 0 := by
  intro f; simp [fix00,F.val,F.raw]

/-- A path from any tile index into a site pinned at tile 0. -/
def Into (x : Nat) (a b : Site) (c q : Nat) : Prop :=
  ∀ t, t ≤ x → ∀ s, Ready a t 0 s → ∀ c' q', (∀ n, Ready b 0 0 n → Good n c' q') → Good s (c+c') (q+q')

/-- A straight segment whose output is pinned at tile 0. -/
theorem enter0 {x : Nat} {a b : Site} {c q : Nat} (k : Nat) (out : Env)
    (len : b.pc = a.pc+k) (bound : b.pc ≤ 249514)
    (ok : claims x 0 a.pc k a.env out c q = true)
    (init : link out b.env id fix00 = true) : Into x a b c q := by
  intro t ht s hs c' q' tail
  rw [len] at bound
  apply linear (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok
  intro n hn f
  exact tail n ⟨by rw [len]; exact hn,link_ok init (idF t 0) (fix00_ok t 0) f⟩

theorem jumpTo {a b : Site} {t t' c q : Nat} {off : BitVec 21} {g : F → F} {s : MachineState}
    (h : Ready a t 0 s) (lt : a.pc < 249514) (jl : read a.pc = .JAL .x0 off)
    (tg : tgt a.pc (signExtend21 off).toNat = some b.pc)
    (edge : link a.env b.env id g = true) (sub : substF t 0 g t' 0)
    (next : ∀ n, Ready b t' 0 n → Good n c q) : Good s (1+c) q := by
  apply basic (direct h.1 lt jl (by simp)) (by simp) rfl
    (n := execInstrBr s (.JAL .x0 off)) rfl
  apply next
  exact ⟨pc_branch h.1 (signExtend21 off) rfl tg,
    (link_ok edge (idF t 0) sub h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem latchGo {E L : Site} {t t' c q : Nat} {r1 r2 : Reg} {off : BitVec 21} {g : F → F}
    {s : MachineState} (h : Ready E t 0 s) (lt : E.pc+1 < 249514)
    (br : read E.pc = .BEQ r1 r2 8) (jl : read (E.pc+1) = .JAL .x0 off)
    (tg : tgt (E.pc+1) (signExtend21 off).toNat = some L.pc)
    (ne : s.getReg r1 ≠ s.getReg r2)
    (edge : link E.env L.env id g = true) (sub : substF t 0 g t' 0)
    (next : ∀ n, Ready L t' 0 n → Good n c q) : Good s (1+(1+c)) q := by
  have jumpPC : At (E.pc+1) (s.setPC (s.pc + 4)) := pc_next h.1 (by omega)
  apply basic (direct h.1 (by omega) br (by simp)) (by simp) rfl (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ne])
  exact jumpTo (a := ⟨E.pc+1,E.env⟩) ⟨jumpPC,h.2.same (fun r => by simp)⟩ lt jl tg edge sub next

theorem latchOut {E X : Site} {t c q : Nat} {r1 r2 : Reg} {s : MachineState}
    (h : Ready E t 0 s) (lt : E.pc+2 < 249514)
    (br : read E.pc = .BEQ r1 r2 8) (tg : tgt E.pc (signExtend13 8).toNat = some X.pc)
    (eq : s.getReg r1 = s.getReg r2)
    (edge : link E.env X.env id fix00 = true)
    (next : ∀ n, Ready X 0 0 n → Good n c q) : Good s (1+c) q := by
  apply basic (direct h.1 (by omega) br (by simp)) (by simp) rfl (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  apply next
  exact ⟨pc_branch h.1 (signExtend13 8) rfl tg,
    (link_ok edge (idF t 0) (fix00_ok t 0) h.2).same (fun r => by simp)⟩

def p1 : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨4096,1048576,512⟩)]⟩

def p1End : Site := ⟨49183,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨2101248,1048576,0⟩)]⟩

def dPrep : Site := ⟨49185,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008))]⟩

def draws : Site := ⟨49189,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨4320,1048576,512⟩), (.x20,some (con 4294971616))]⟩

def drawEnd : Site := ⟨81957,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨8392928,1048576,0⟩), (.x20,some (con 4294971616))]⟩

def pPrep : Site := ⟨81959,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008))]⟩

def perms : Site := ⟨81964,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨4136,1048576,32768⟩), (.x12,some ⟨4848615424,2949120,92160⟩)]⟩

def permMid : Site := ⟨118828,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨1052712,1048576,0⟩), (.x12,some ⟨4851564544,2949120,0⟩)]⟩

def permBump : Site := ⟨118829,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨1052712,1048576,0⟩), (.x12,some ⟨4851564544,2949120,0⟩)]⟩

def permsB : Site := ⟨118829,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨4136,1048576,32768⟩), (.x12,some ⟨4848615424,2949120,92160⟩)]⟩

def permEndB : Site := ⟨155693,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨1052712,1048576,0⟩), (.x12,some ⟨4851564544,2949120,0⟩)]⟩

def pLatch : Site := ⟨155694,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨1052712,1048576,0⟩), (.x12,some ⟨4851564544,2949120,0⟩)]⟩

def jumpG : Site := ⟨155696,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008))]⟩

def tailG : Site := ⟨249482,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008))]⟩

def tailEnd : Site := ⟨249513,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 16383)), (.x28,some (con 92160)), (.x26,some (con 92032)), (.x20,some (con 16928164848)), (.x1,some (con 33120)), (.x2,some (con 33376)), (.x3,some (con 34368)), (.x4,some (con 35520)), (.x6,some (con 36192)), (.x9,some (con 36992)), (.x14,some (con 37664)), (.x15,some (con 38816)), (.x16,some (con 39808)), (.x17,some (con 40608)), (.x18,some (con 41280)), (.x19,some (con 42432)), (.x22,some (con 43104)), (.x23,some (con 43904)), (.x24,some (con 44576)), (.x25,some (con 45728)), (.x12,some (con 4848569328))]⟩

def groupsA : Site := ⟨155697,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 16383)), (.x28,some (con 92160)), (.x26,some (con 92032)), (.x20,some (con 16928164848)), (.x1,some (con 33120)), (.x2,some (con 33376)), (.x3,some (con 34368)), (.x4,some (con 35520)), (.x6,some (con 36192)), (.x9,some (con 36992)), (.x14,some (con 37664)), (.x15,some (con 38816)), (.x16,some (con 39808)), (.x17,some (con 40608)), (.x18,some (con 41280)), (.x19,some (con 42432)), (.x22,some (con 43104)), (.x23,some (con 43904)), (.x24,some (con 44576)), (.x25,some (con 45728)), (.x12,some ⟨4848569328,2949120,2949120⟩)]⟩

def gMid : Site := ⟨168241,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 16383)), (.x28,some (con 92160)), (.x26,some (con 92032)), (.x20,some (con 16928164848)), (.x1,some (con 33120)), (.x2,some (con 33376)), (.x3,some (con 34368)), (.x4,some (con 35520)), (.x6,some (con 36192)), (.x9,some (con 36992)), (.x14,some (con 37664)), (.x15,some (con 38816)), (.x16,some (con 39808)), (.x17,some (con 40608)), (.x18,some (con 41280)), (.x19,some (con 42432)), (.x22,some (con 43104)), (.x23,some (con 43904)), (.x24,some (con 44576)), (.x25,some (con 45728)), (.x12,some ⟨4851518448,2949120,0⟩)]⟩

def groupsB : Site := ⟨168241,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 16383)), (.x28,some (con 92160)), (.x26,some (con 92032)), (.x20,some (con 16928164848)), (.x1,some (con 33120)), (.x2,some (con 33376)), (.x3,some (con 34368)), (.x4,some (con 35520)), (.x6,some (con 36192)), (.x9,some (con 36992)), (.x14,some (con 37664)), (.x15,some (con 38816)), (.x16,some (con 39808)), (.x17,some (con 40608)), (.x18,some (con 41280)), (.x19,some (con 42432)), (.x22,some (con 43104)), (.x23,some (con 43904)), (.x24,some (con 44576)), (.x25,some (con 45728)), (.x12,some ⟨4848569328,2949120,2949120⟩)]⟩

def gLatch : Site := ⟨180785,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 16383)), (.x28,some (con 92160)), (.x26,some (con 92032)), (.x20,some (con 16928164848)), (.x1,some (con 33120)), (.x2,some (con 33376)), (.x3,some (con 34368)), (.x4,some (con 35520)), (.x6,some (con 36192)), (.x9,some (con 36992)), (.x14,some (con 37664)), (.x15,some (con 38816)), (.x16,some (con 39808)), (.x17,some (con 40608)), (.x18,some (con 41280)), (.x19,some (con 42432)), (.x22,some (con 43104)), (.x23,some (con 43904)), (.x24,some (con 44576)), (.x25,some (con 45728)), (.x12,some ⟨4851518448,2949120,0⟩)]⟩

def p1Step : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨4608,1048576,512⟩)]

def dOut : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some (con 4320)), (.x20,some (con 4294971616))]

def drawStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨4832,1048576,512⟩), (.x20,some (con 4294971616))]

def pOut : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some (con 4136)), (.x12,some (con 4848615424))]

def permStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 4311744512)), (.x22,some (con 4320134144)), (.x23,some (con 4848618032)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 65736)), (.x31,some (con 18446744073709549008)), (.x10,some ⟨36904,1048576,32768⟩), (.x12,some ⟨4848707584,2949120,92160⟩)]

def gStep : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 16383)), (.x28,some (con 92160)), (.x26,some (con 92032)), (.x20,some (con 16928164848)), (.x1,some (con 33120)), (.x2,some (con 33376)), (.x3,some (con 34368)), (.x4,some (con 35520)), (.x6,some (con 36192)), (.x9,some (con 36992)), (.x14,some (con 37664)), (.x15,some (con 38816)), (.x16,some (con 39808)), (.x17,some (con 40608)), (.x18,some (con 41280)), (.x19,some (con 42432)), (.x22,some (con 43104)), (.x23,some (con 43904)), (.x24,some (con 44576)), (.x25,some (con 45728)), (.x12,some ⟨4851518448,2949120,2949120⟩)]

theorem startLink : link tileZero.env p1.env id fix00 = true := by decide +kernel

theorem p1Path : Path 4094 p1 p1End 163840 16384 :=
  unroll (c := 40) (q := 4) 4095 12 p1Step rfl (by decide) p1Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawPrepPath : Into 4094 dPrep draws 4 0 :=
  enter0 4 dOut rfl (by decide)
    (by decide +kernel) (by decide +kernel)

theorem drawPath : Path 4088 draws drawEnd 98304 0 :=
  unroll (c := 6) (q := 0) 16383 2 drawStep rfl (by decide) drawGPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permPrepPath : Into 4094 pPrep perms 5 0 :=
  enter0 5 pOut rfl (by decide)
    (by decide +kernel) (by decide +kernel)

theorem permPathA : Path 4095 perms permMid 155648 4096 :=
  unroll (c := 4864) (q := 128) 31 1152 permStep rfl (by decide) permAPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bumpA : Path 4095 permMid permBump 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem permPathB : Path 4095 permsB permEndB 155648 4096 :=
  unroll (c := 4864) (q := 128) 31 1152 permStep rfl (by decide) permBPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bumpB : Path 4095 permEndB pLatch 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem tailPath : Path 4095 tailG tailEnd 31 0 :=
  plain 31 rfl (by decide) (by decide +kernel)

theorem groupChunkA0 : SegC 4095 0 155697 196 groupsA.env groupMid1 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA1 : SegC 4095 0 155893 196 groupMid1 groupMid2 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA2 : SegC 4095 0 156089 196 groupMid2 groupMid3 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA3 : SegC 4095 0 156285 196 groupMid3 groupMid4 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA4 : SegC 4095 0 156481 196 groupMid4 groupMid5 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA5 : SegC 4095 0 156677 196 groupMid5 groupMid6 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA6 : SegC 4095 0 156873 196 groupMid6 groupMid7 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA7 : SegC 4095 0 157069 196 groupMid7 groupMid8 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA8 : SegC 4095 0 157265 196 groupMid8 groupMid9 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA9 : SegC 4095 0 157461 196 groupMid9 groupMid10 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA10 : SegC 4095 0 157657 196 groupMid10 groupMid11 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA11 : SegC 4095 0 157853 196 groupMid11 groupMid12 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA12 : SegC 4095 0 158049 196 groupMid12 groupMid13 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA13 : SegC 4095 0 158245 196 groupMid13 groupMid14 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA14 : SegC 4095 0 158441 196 groupMid14 groupMid15 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA15 : SegC 4095 0 158637 196 groupMid15 groupMid16 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA16 : SegC 4095 0 158833 196 groupMid16 groupMid17 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA17 : SegC 4095 0 159029 196 groupMid17 groupMid18 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA18 : SegC 4095 0 159225 196 groupMid18 groupMid19 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA19 : SegC 4095 0 159421 196 groupMid19 groupMid20 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA20 : SegC 4095 0 159617 196 groupMid20 groupMid21 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA21 : SegC 4095 0 159813 196 groupMid21 groupMid22 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA22 : SegC 4095 0 160009 196 groupMid22 groupMid23 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA23 : SegC 4095 0 160205 196 groupMid23 groupMid24 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA24 : SegC 4095 0 160401 196 groupMid24 groupMid25 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA25 : SegC 4095 0 160597 196 groupMid25 groupMid26 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA26 : SegC 4095 0 160793 196 groupMid26 groupMid27 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA27 : SegC 4095 0 160989 196 groupMid27 groupMid28 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA28 : SegC 4095 0 161185 196 groupMid28 groupMid29 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA29 : SegC 4095 0 161381 196 groupMid29 groupMid30 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA30 : SegC 4095 0 161577 196 groupMid30 groupMid31 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA31 : SegC 4095 0 161773 196 groupMid31 groupMid32 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA32 : SegC 4095 0 161969 196 groupMid32 groupMid33 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA33 : SegC 4095 0 162165 196 groupMid33 groupMid34 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA34 : SegC 4095 0 162361 196 groupMid34 groupMid35 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA35 : SegC 4095 0 162557 196 groupMid35 groupMid36 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA36 : SegC 4095 0 162753 196 groupMid36 groupMid37 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA37 : SegC 4095 0 162949 196 groupMid37 groupMid38 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA38 : SegC 4095 0 163145 196 groupMid38 groupMid39 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA39 : SegC 4095 0 163341 196 groupMid39 groupMid40 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA40 : SegC 4095 0 163537 196 groupMid40 groupMid41 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA41 : SegC 4095 0 163733 196 groupMid41 groupMid42 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA42 : SegC 4095 0 163929 196 groupMid42 groupMid43 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA43 : SegC 4095 0 164125 196 groupMid43 groupMid44 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA44 : SegC 4095 0 164321 196 groupMid44 groupMid45 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA45 : SegC 4095 0 164517 196 groupMid45 groupMid46 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA46 : SegC 4095 0 164713 196 groupMid46 groupMid47 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA47 : SegC 4095 0 164909 196 groupMid47 groupMid48 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA48 : SegC 4095 0 165105 196 groupMid48 groupMid49 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA49 : SegC 4095 0 165301 196 groupMid49 groupMid50 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA50 : SegC 4095 0 165497 196 groupMid50 groupMid51 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA51 : SegC 4095 0 165693 196 groupMid51 groupMid52 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA52 : SegC 4095 0 165889 196 groupMid52 groupMid53 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA53 : SegC 4095 0 166085 196 groupMid53 groupMid54 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA54 : SegC 4095 0 166281 196 groupMid54 groupMid55 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA55 : SegC 4095 0 166477 196 groupMid55 groupMid56 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA56 : SegC 4095 0 166673 196 groupMid56 groupMid57 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA57 : SegC 4095 0 166869 196 groupMid57 groupMid58 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA58 : SegC 4095 0 167065 196 groupMid58 groupMid59 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA59 : SegC 4095 0 167261 196 groupMid59 groupMid60 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA60 : SegC 4095 0 167457 196 groupMid60 groupMid61 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA61 : SegC 4095 0 167653 196 groupMid61 groupMid62 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA62 : SegC 4095 0 167849 196 groupMid62 groupMid63 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA63 : SegC 4095 0 168045 196 groupMid63 gStep 637 63 :=
  SegC.of (by decide +kernel)

theorem groupSegA : SegC 4095 0 155697 12544 groupsA.env gStep 40768 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkA0).join groupChunkA1).join groupChunkA2).join groupChunkA3).join groupChunkA4).join groupChunkA5).join groupChunkA6).join groupChunkA7).join groupChunkA8).join groupChunkA9).join groupChunkA10).join groupChunkA11).join groupChunkA12).join groupChunkA13).join groupChunkA14).join groupChunkA15).join groupChunkA16).join groupChunkA17).join groupChunkA18).join groupChunkA19).join groupChunkA20).join groupChunkA21).join groupChunkA22).join groupChunkA23).join groupChunkA24).join groupChunkA25).join groupChunkA26).join groupChunkA27).join groupChunkA28).join groupChunkA29).join groupChunkA30).join groupChunkA31).join groupChunkA32).join groupChunkA33).join groupChunkA34).join groupChunkA35).join groupChunkA36).join groupChunkA37).join groupChunkA38).join groupChunkA39).join groupChunkA40).join groupChunkA41).join groupChunkA42).join groupChunkA43).join groupChunkA44).join groupChunkA45).join groupChunkA46).join groupChunkA47).join groupChunkA48).join groupChunkA49).join groupChunkA50).join groupChunkA51).join groupChunkA52).join groupChunkA53).join groupChunkA54).join groupChunkA55).join groupChunkA56).join groupChunkA57).join groupChunkA58).join groupChunkA59).join groupChunkA60).join groupChunkA61).join groupChunkA62).join groupChunkA63

theorem groupChunkB0 : SegC 4095 0 168241 196 groupsB.env groupMid1 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB1 : SegC 4095 0 168437 196 groupMid1 groupMid2 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB2 : SegC 4095 0 168633 196 groupMid2 groupMid3 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB3 : SegC 4095 0 168829 196 groupMid3 groupMid4 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB4 : SegC 4095 0 169025 196 groupMid4 groupMid5 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB5 : SegC 4095 0 169221 196 groupMid5 groupMid6 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB6 : SegC 4095 0 169417 196 groupMid6 groupMid7 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB7 : SegC 4095 0 169613 196 groupMid7 groupMid8 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB8 : SegC 4095 0 169809 196 groupMid8 groupMid9 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB9 : SegC 4095 0 170005 196 groupMid9 groupMid10 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB10 : SegC 4095 0 170201 196 groupMid10 groupMid11 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB11 : SegC 4095 0 170397 196 groupMid11 groupMid12 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB12 : SegC 4095 0 170593 196 groupMid12 groupMid13 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB13 : SegC 4095 0 170789 196 groupMid13 groupMid14 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB14 : SegC 4095 0 170985 196 groupMid14 groupMid15 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB15 : SegC 4095 0 171181 196 groupMid15 groupMid16 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB16 : SegC 4095 0 171377 196 groupMid16 groupMid17 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB17 : SegC 4095 0 171573 196 groupMid17 groupMid18 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB18 : SegC 4095 0 171769 196 groupMid18 groupMid19 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB19 : SegC 4095 0 171965 196 groupMid19 groupMid20 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB20 : SegC 4095 0 172161 196 groupMid20 groupMid21 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB21 : SegC 4095 0 172357 196 groupMid21 groupMid22 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB22 : SegC 4095 0 172553 196 groupMid22 groupMid23 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB23 : SegC 4095 0 172749 196 groupMid23 groupMid24 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB24 : SegC 4095 0 172945 196 groupMid24 groupMid25 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB25 : SegC 4095 0 173141 196 groupMid25 groupMid26 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB26 : SegC 4095 0 173337 196 groupMid26 groupMid27 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB27 : SegC 4095 0 173533 196 groupMid27 groupMid28 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB28 : SegC 4095 0 173729 196 groupMid28 groupMid29 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB29 : SegC 4095 0 173925 196 groupMid29 groupMid30 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB30 : SegC 4095 0 174121 196 groupMid30 groupMid31 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB31 : SegC 4095 0 174317 196 groupMid31 groupMid32 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB32 : SegC 4095 0 174513 196 groupMid32 groupMid33 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB33 : SegC 4095 0 174709 196 groupMid33 groupMid34 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB34 : SegC 4095 0 174905 196 groupMid34 groupMid35 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB35 : SegC 4095 0 175101 196 groupMid35 groupMid36 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB36 : SegC 4095 0 175297 196 groupMid36 groupMid37 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB37 : SegC 4095 0 175493 196 groupMid37 groupMid38 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB38 : SegC 4095 0 175689 196 groupMid38 groupMid39 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB39 : SegC 4095 0 175885 196 groupMid39 groupMid40 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB40 : SegC 4095 0 176081 196 groupMid40 groupMid41 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB41 : SegC 4095 0 176277 196 groupMid41 groupMid42 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB42 : SegC 4095 0 176473 196 groupMid42 groupMid43 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB43 : SegC 4095 0 176669 196 groupMid43 groupMid44 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB44 : SegC 4095 0 176865 196 groupMid44 groupMid45 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB45 : SegC 4095 0 177061 196 groupMid45 groupMid46 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB46 : SegC 4095 0 177257 196 groupMid46 groupMid47 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB47 : SegC 4095 0 177453 196 groupMid47 groupMid48 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB48 : SegC 4095 0 177649 196 groupMid48 groupMid49 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB49 : SegC 4095 0 177845 196 groupMid49 groupMid50 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB50 : SegC 4095 0 178041 196 groupMid50 groupMid51 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB51 : SegC 4095 0 178237 196 groupMid51 groupMid52 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB52 : SegC 4095 0 178433 196 groupMid52 groupMid53 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB53 : SegC 4095 0 178629 196 groupMid53 groupMid54 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB54 : SegC 4095 0 178825 196 groupMid54 groupMid55 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB55 : SegC 4095 0 179021 196 groupMid55 groupMid56 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB56 : SegC 4095 0 179217 196 groupMid56 groupMid57 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB57 : SegC 4095 0 179413 196 groupMid57 groupMid58 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB58 : SegC 4095 0 179609 196 groupMid58 groupMid59 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB59 : SegC 4095 0 179805 196 groupMid59 groupMid60 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB60 : SegC 4095 0 180001 196 groupMid60 groupMid61 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB61 : SegC 4095 0 180197 196 groupMid61 groupMid62 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB62 : SegC 4095 0 180393 196 groupMid62 groupMid63 637 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB63 : SegC 4095 0 180589 196 groupMid63 gStep 637 63 :=
  SegC.of (by decide +kernel)

theorem groupSegB : SegC 4095 0 168241 12544 groupsB.env gStep 40768 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkB0).join groupChunkB1).join groupChunkB2).join groupChunkB3).join groupChunkB4).join groupChunkB5).join groupChunkB6).join groupChunkB7).join groupChunkB8).join groupChunkB9).join groupChunkB10).join groupChunkB11).join groupChunkB12).join groupChunkB13).join groupChunkB14).join groupChunkB15).join groupChunkB16).join groupChunkB17).join groupChunkB18).join groupChunkB19).join groupChunkB20).join groupChunkB21).join groupChunkB22).join groupChunkB23).join groupChunkB24).join groupChunkB25).join groupChunkB26).join groupChunkB27).join groupChunkB28).join groupChunkB29).join groupChunkB30).join groupChunkB31).join groupChunkB32).join groupChunkB33).join groupChunkB34).join groupChunkB35).join groupChunkB36).join groupChunkB37).join groupChunkB38).join groupChunkB39).join groupChunkB40).join groupChunkB41).join groupChunkB42).join groupChunkB43).join groupChunkB44).join groupChunkB45).join groupChunkB46).join groupChunkB47).join groupChunkB48).join groupChunkB49).join groupChunkB50).join groupChunkB51).join groupChunkB52).join groupChunkB53).join groupChunkB54).join groupChunkB55).join groupChunkB56).join groupChunkB57).join groupChunkB58).join groupChunkB59).join groupChunkB60).join groupChunkB61).join groupChunkB62).join groupChunkB63

theorem groupPathA : Path 4095 groupsA gMid 40768 4032 :=
  unrollS (c := 40768) (q := 4032) 0 12544 gStep rfl (by decide) groupPeriodA groupSegA
    (by decide +kernel) (by decide +kernel)

theorem groupPathB : Path 4095 groupsB gLatch 40768 4032 :=
  unrollS (c := 40768) (q := 4032) 0 12544 gStep rfl (by decide) groupPeriodB groupSegB
    (by decide +kernel) (by decide +kernel)

theorem permLink : link permBump.env permsB.env id lift = true := by decide +kernel
theorem groupLink : link gMid.env groupsB.env id lift = true := by decide +kernel

/-! Loop bodies, one iteration each (tile `t` even). -/
theorem p1Body (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready p1 t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready p1End t 0 n → Good n c' q') :
    Good s (163840+c') (16384+q') := p1Path t ht s h c' q' tail

theorem permBody (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready perms t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready pLatch (t+1) 0 n → Good n c' q') :
    Good s (311298+c') (8192+q') := by
  rw [show 311298+c' = 155648+(1+(155648+(1+c'))) by omega,
      show 8192+q' = 4096+(0+(4096+(0+q'))) by omega]
  apply permPathA t (by omega) s h
  intro n1 h1
  apply bumpA t (by omega) n1 h1
  intro n2 h2
  apply permPathB (t+1) (by omega) n2 ⟨h2.1,link_ok permLink (idF t 0) (lift_ok t) h2.2⟩
  intro n3 h3
  exact bumpB (t+1) (by omega) n3 h3 c' q' tail

theorem groupBody (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready groupsA t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready gLatch (t+1) 0 n → Good n c' q') :
    Good s (81536+c') (8064+q') := by
  rw [show 81536+c' = 40768+(40768+c') by omega, show 8064+q' = 4032+(4032+q') by omega]
  apply groupPathA t (by omega) s h
  intro n1 h1
  exact groupPathB (t+1) (by omega) n1 ⟨h1.1,link_ok groupLink (idF t 0) (lift_ok t) h1.2⟩ c' q' tail

end C19B.Prover
