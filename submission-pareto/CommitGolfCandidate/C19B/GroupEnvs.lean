import CommitGolfCandidate.C19B.Affine

/-! Abstract register states at the chunk boundaries of one group half (build A). -/
namespace C19B.Prover
open CommitGolf RiscvZkvm.Rv64

def groupMid1 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598323328,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598323328,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126811648,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid2 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126815040,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598323360,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126815744,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid3 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598323424,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598323424,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126819840,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid4 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598323648,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598323648,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126823936,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid5 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126827136,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598323744,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126828032,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid6 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598323776,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598323584,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126832128,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid7 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126836160,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598323776,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126836224,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid8 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126840064,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598323808,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126840320,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid9 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598323808,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598323840,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126844416,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid10 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126848064,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324096,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126848512,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid11 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126852288,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324128,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126852608,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid12 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324224,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324224,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126856704,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid13 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324064,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324064,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126860800,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid14 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126863296,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324448,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126864896,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid15 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126867200,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324480,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126868992,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid16 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324480,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324512,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126873088,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid17 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126875200,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324544,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126877184,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid18 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126879360,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324576,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126881280,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid19 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324832,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324672,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126885376,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid20 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324736,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324736,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126889472,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid21 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126892416,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324896,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126893568,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid22 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126896448,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598324896,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126897664,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid23 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324992,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324992,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126901760,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid24 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126904320,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598325216,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126905856,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid25 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126908544,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598325344,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126909952,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid26 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598325344,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598325152,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126914048,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid27 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598325184,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324928,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126918144,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid28 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598324992,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598324992,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126922240,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid29 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598325152,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598325152,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126926336,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupMid30 : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨9126931776,262144,131072⟩), (.x11,some (con 64)), (.x12,some ⟨8598325184,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,4096,2048⟩), (.x23,some ⟨9126930432,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

def groupStep : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨8598325216,4096,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8598325216,4096,2048⟩), (.x13,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some (con 8606712832)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,4096,2048⟩), (.x23,some ⟨9126938624,262144,131072⟩), (.x24,some (con 9932111872)), (.x27,some (con 16383)), (.x28,some (con 4096))]

end C19B.Prover
