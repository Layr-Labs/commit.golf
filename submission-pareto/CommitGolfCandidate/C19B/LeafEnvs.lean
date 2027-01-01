import CommitGolfCandidate.C19B.Affine

/-! Abstract register states at the chunk boundaries of one leaf half (build A). -/
namespace C19B.Prover
open CommitGolf RiscvZkvm.Rv64

def leafMid1 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨13312,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126806624,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126807552,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid2 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨22584,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨22496,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126807552,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid3 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨31800,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126808960,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126807552,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid4 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨41216,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126810112,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126811648,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid5 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨50488,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨50400,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126811648,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid6 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨59704,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨59616,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126811648,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid7 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨69120,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨69088,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126811648,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid8 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨78392,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨78304,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126815744,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid9 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨87608,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨87520,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126815744,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid10 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨96904,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126815744,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid11 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨106296,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨106208,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126819840,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid12 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨115512,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨115424,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126819840,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid13 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨124984,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨124896,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126819840,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid14 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨134200,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨134112,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126819840,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid15 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨143416,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨143328,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126823936,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid16 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨152832,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨152800,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126823936,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid17 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨162104,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨162016,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126823936,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid18 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨171320,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨171232,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126828032,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid19 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨180736,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨180704,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126828032,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid20 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨189832,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126828032,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid21 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨199224,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126829888,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126828032,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid22 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨208640,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨208608,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126832128,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid23 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨217912,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126832224,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126832128,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid24 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨227128,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126833376,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126832128,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid25 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨236544,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨236512,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126836224,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid26 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨245816,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨245728,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126836224,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid27 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨255032,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126836864,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126836224,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid28 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨264448,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨264416,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126836224,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid29 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨273720,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨273632,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126840320,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid30 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨282936,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126840352,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126840320,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid31 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨292352,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨292320,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126840320,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid32 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨301624,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨301536,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126844416,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid33 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨311040,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨311008,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126844416,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid34 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨320256,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨320224,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126844416,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid35 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨329528,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨329440,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126844416,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid36 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨338944,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126847328,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126848512,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid37 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨348160,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨348128,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126848512,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid38 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨357432,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨357344,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126848512,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid39 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨366648,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126850816,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126852608,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid40 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨376064,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨376032,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126852608,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid41 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨385336,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨385248,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126852608,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid42 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨394552,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126854304,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126852608,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid43 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨403848,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126856704,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid44 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨413240,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨413152,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126856704,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid45 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨422456,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126857792,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126856704,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid46 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨431928,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨431840,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126860800,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid47 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨441144,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨441056,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126860800,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid48 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨450360,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126861280,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126860800,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid49 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨459832,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨459744,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126860800,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid50 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨469048,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨468960,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126864896,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid51 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨478264,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126864768,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126864896,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid52 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨487736,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨487648,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126864896,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid53 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨496776,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126868992,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid54 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨506168,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126868256,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126868992,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid55 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨515640,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨515552,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126868992,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid56 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨525056,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126870592,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126868992,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid57 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨534072,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126871744,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126873088,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid58 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨543544,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨543456,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126873088,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid59 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨552760,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126874080,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126873088,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid60 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨561976,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126875232,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126877184,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid61 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨571448,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨571360,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126877184,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid62 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨580664,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨580576,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126877184,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid63 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨590080,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126878720,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126877184,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid64 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨599352,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨599264,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126881280,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid65 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨608568,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨608480,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126881280,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid66 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨617984,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨617864,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126881280,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid67 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨627256,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨627168,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126885376,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid68 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨636472,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨636384,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126885376,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid69 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨645888,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨645856,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126885376,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid70 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨655160,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨655072,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126885376,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid71 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨664376,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨664288,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126889472,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid72 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨673792,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126889184,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126889472,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid73 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨683064,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨682976,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126889472,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid74 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨692280,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨692192,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126893568,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid75 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨701696,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126892672,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126893568,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid76 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨710792,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126893568,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid77 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨720184,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨720096,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126893568,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid78 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨729600,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126896160,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126897664,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid79 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨738872,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨738784,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126897664,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid80 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨748088,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨748000,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126897664,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid81 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨757504,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨757472,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126897664,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid82 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨766776,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨766688,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126901760,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid83 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨775992,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨775904,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126901760,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid84 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨785408,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨785376,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126901760,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid85 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨794680,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨794592,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126905856,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid86 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨803896,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨803720,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126905856,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid87 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨813312,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨813280,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126905856,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid88 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨822584,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨822496,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126905856,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid89 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨832000,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨831968,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126909952,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid90 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨841216,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨841184,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126909952,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid91 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨850488,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨850400,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126909952,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid92 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨859704,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126912448,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126914048,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid93 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨869120,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨869088,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126914048,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid94 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨878392,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨878304,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126914048,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid95 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨887608,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126915936,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126914048,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid96 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨897024,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨896992,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126918144,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid97 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨906296,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨906208,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126918144,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid98 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨915512,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126919424,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126918144,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid99 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨924808,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126922240,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid100 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨934200,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨934112,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126922240,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid101 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨943416,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126922912,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126922240,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid102 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨952888,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨952800,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126922240,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid103 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨962104,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨962016,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126926336,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid104 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨971320,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126926400,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126926336,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid105 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨980736,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨980704,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126926336,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid106 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨990008,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨989920,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126930432,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid107 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨999224,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126929888,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126930432,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid108 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨1008640,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨1008608,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126930432,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid109 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some (con 9932111872)), (.x11,some (con 200)), (.x12,some ⟨1017736,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126930432,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid110 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨1027128,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126933376,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126934528,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid111 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨1036544,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨1036512,2097152,1048576⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126934528,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafMid112 : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨1045816,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126935712,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126934528,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

def leafStep : Env :=
  [(.x5,some (con 0)), (.x7,some (con 4096)), (.x8,some (con 4294971392)), (.x9,some (con 8589934592)), (.x10,some ⟨1052672,2097152,1048576⟩), (.x11,some (con 200)), (.x12,some ⟨9126936544,262144,131072⟩), (.x13,some (con 1)), (.x18,some (con 4096)), (.x19,some (con 536870912)), (.x20,some ⟨9126938624,262144,131072⟩), (.x21,some (con 9663676416)), (.x24,some (con 9932111872)), (.x28,some (con 9663678464))]

end C19B.Prover
