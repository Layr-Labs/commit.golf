import CommitGolfCandidate.D2Chunks
import CommitGolfCandidate.D2CoreFull
import CommitGolfCandidate.D2CoreRagged
import CommitGolfCandidate.RDGroup
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4
def refPC (j : Fin 126) := 81981+1016*j.val+2*(j.val/42)
private theorem fullLen (g : Nat) : (instructions g fullCore).length=1002 :=
  (instructions_length g 0 fullCore).trans fullFacts.2.2.2.2.1
private theorem ex0 : listedFast (81981+1016*0) (instructions 0 fullCore)=true := by decide +kernel
private theorem ex1 : listedFast (81981+1016*1) (instructions 1 fullCore)=true := by decide +kernel
private theorem ex2 : listedFast (81981+1016*2) (instructions 2 fullCore)=true := by decide +kernel
private theorem ex3 : listedFast (81981+1016*3) (instructions 3 fullCore)=true := by decide +kernel
private theorem ex4 : listedFast (81981+1016*4) (instructions 4 fullCore)=true := by decide +kernel
private theorem ex5 : listedFast (81981+1016*5) (instructions 5 fullCore)=true := by decide +kernel
private theorem ex6 : listedFast (81981+1016*6) (instructions 6 fullCore)=true := by decide +kernel
private theorem ex7 : listedFast (81981+1016*7) (instructions 7 fullCore)=true := by decide +kernel
private theorem ex8 : listedFast (81981+1016*8) (instructions 8 fullCore)=true := by decide +kernel
private theorem ex9 : listedFast (81981+1016*9) (instructions 9 fullCore)=true := by decide +kernel
private theorem ex10 : listedFast (81981+1016*10) (instructions 10 fullCore)=true := by decide +kernel
private theorem ex11 : listedFast (81981+1016*11) (instructions 11 fullCore)=true := by decide +kernel
private theorem ex12 : listedFast (81981+1016*12) (instructions 12 fullCore)=true := by decide +kernel
private theorem ex13 : listedFast (81981+1016*13) (instructions 13 fullCore)=true := by decide +kernel
private theorem ex14 : listedFast (81981+1016*14) (instructions 14 fullCore)=true := by decide +kernel
private theorem ex15 : listedFast (81981+1016*15) (instructions 15 fullCore)=true := by decide +kernel
private theorem ex16 : listedFast (81981+1016*16) (instructions 16 fullCore)=true := by decide +kernel
private theorem ex17 : listedFast (81981+1016*17) (instructions 17 fullCore)=true := by decide +kernel
private theorem ex18 : listedFast (81981+1016*18) (instructions 18 fullCore)=true := by decide +kernel
private theorem ex19 : listedFast (81981+1016*19) (instructions 19 fullCore)=true := by decide +kernel
private theorem ex20 : listedFast (81981+1016*20) (instructions 20 fullCore)=true := by decide +kernel
private theorem ex21 : listedFast (81981+1016*21) (instructions 21 fullCore)=true := by decide +kernel
private theorem ex22 : listedFast (81981+1016*22) (instructions 22 fullCore)=true := by decide +kernel
private theorem ex23 : listedFast (81981+1016*23) (instructions 23 fullCore)=true := by decide +kernel
private theorem ex24 : listedFast (81981+1016*24) (instructions 24 fullCore)=true := by decide +kernel
private theorem ex25 : listedFast (81981+1016*25) (instructions 25 fullCore)=true := by decide +kernel
private theorem ex26 : listedFast (81981+1016*26) (instructions 26 fullCore)=true := by decide +kernel
private theorem ex27 : listedFast (81981+1016*27) (instructions 27 fullCore)=true := by decide +kernel
private theorem ex28 : listedFast (81981+1016*28) (instructions 28 fullCore)=true := by decide +kernel
private theorem ex29 : listedFast (81981+1016*29) (instructions 29 fullCore)=true := by decide +kernel
private theorem ex30 : listedFast (81981+1016*30) (instructions 30 fullCore)=true := by decide +kernel
private theorem ex31 : listedFast (81981+1016*31) (instructions 31 fullCore)=true := by decide +kernel
private theorem ex32 : listedFast (81981+1016*32) (instructions 32 fullCore)=true := by decide +kernel
private theorem ex33 : listedFast (81981+1016*33) (instructions 33 fullCore)=true := by decide +kernel
private theorem ex34 : listedFast (81981+1016*34) (instructions 34 fullCore)=true := by decide +kernel
private theorem ex35 : listedFast (81981+1016*35) (instructions 35 fullCore)=true := by decide +kernel
private theorem ex36 : listedFast (81981+1016*36) (instructions 36 fullCore)=true := by decide +kernel
private theorem ex37 : listedFast (81981+1016*37) (instructions 37 fullCore)=true := by decide +kernel
private theorem ex38 : listedFast (81981+1016*38) (instructions 38 fullCore)=true := by decide +kernel
private theorem ex39 : listedFast (81981+1016*39) (instructions 39 fullCore)=true := by decide +kernel
private theorem ex40 : listedFast (81981+1016*40) (instructions 40 fullCore)=true := by decide +kernel
private theorem ex41 : listedFast (81981+1016*41) (instructions 41 fullCore)=true := by decide +kernel
private theorem exemplars : ∀ g : Fin 42,listedFast (81981+1016*g.val) (instructions g.val fullCore)=true := by
  intro g;fin_cases g
  · exact ex0
  · exact ex1
  · exact ex2
  · exact ex3
  · exact ex4
  · exact ex5
  · exact ex6
  · exact ex7
  · exact ex8
  · exact ex9
  · exact ex10
  · exact ex11
  · exact ex12
  · exact ex13
  · exact ex14
  · exact ex15
  · exact ex16
  · exact ex17
  · exact ex18
  · exact ex19
  · exact ex20
  · exact ex21
  · exact ex22
  · exact ex23
  · exact ex24
  · exact ex25
  · exact ex26
  · exact ex27
  · exact ex28
  · exact ex29
  · exact ex30
  · exact ex31
  · exact ex32
  · exact ex33
  · exact ex34
  · exact ex35
  · exact ex36
  · exact ex37
  · exact ex38
  · exact ex39
  · exact ex40
  · exact ex41
private def chunks (j : Fin 126) := ([[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[3, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 25],
[11, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 17],
[19, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 9],
[27, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 1],
[35, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 7],
[43, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 49],
[1, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 41],
[9, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 33],
[3, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 25],
[11, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 17],
[19, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 9],
[27, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 1],
[35, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 7],
[43, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 49],
[1, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 41],
[9, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 33],
[3, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 25],
[11, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 17],
[19, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 9],
[27, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 1],
[35, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 7],
[43, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 49],
[1, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 41],
[9, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 33],
[3, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 25],
[11, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 17],
[19, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 9],
[27, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 1],
[35, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 7],
[43, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 49],
[1, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 41],
[9, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 33],
[3, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 25],
[11, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 17],
[19, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 9],
[27, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 1],
[35, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 7],
[43, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 49],
[1, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 41],
[9, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 33],
[3, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 25],
[11, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 17],
[17, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 11],
[25, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 3],
[33, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 9],
[41, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 1],
[49, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 43],
[7, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 35],
[1, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 27],
[9, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 19],
[17, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 11],
[25, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 3],
[33, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 9],
[41, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 1],
[49, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 43],
[7, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 35],
[1, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 27],
[9, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 19],
[17, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 11],
[25, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 3],
[33, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 9],
[41, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 1],
[49, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 43],
[7, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 35],
[1, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 27],
[9, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 19],
[17, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 11],
[25, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 3],
[33, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 9],
[41, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 1],
[49, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 43],
[7, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 35],
[1, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 27],
[9, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 19],
[17, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 11],
[25, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 3],
[33, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 9],
[41, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 1],
[49, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 43],
[7, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 35],
[1, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 27],
[9, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 19],
[17, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 11],
[25, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 50, 14, 3]] : List (List Nat))[j.val]?.getD []
private theorem chunkSites : ∀ j:Fin 126,42≤j.val → compareChunks (refPC j) (refPC ⟨j.val-42,by omega⟩) (chunks j)=true ∧ (chunks j).sum=1002 ∧ refPC j+1002≤261754 := by decide +kernel
private theorem copyListed {a b : Nat} {xs : List Instr} {ns : List Nat} (base : listed b xs) (cmp : compareChunks a b ns=true)
    (len : ns.sum=xs.length) (fa : a+xs.length≤261754) (fb : b+xs.length≤261754) : listed a xs := by
  apply List.all_eq_true.mpr
  intro k mem
  have ok:=List.all_eq_true.mp base k mem
  unfold hasOp at *
  have e:=copiedWords cmp k.val (len.symm ▸ k.isLt)
  rw [opEq (a:=a+k.val) (b:=b+k.val) (by have:=k.isLt;omega) (by have:=k.isLt;omega) e]
  exact ok
theorem bulkListed (j : Fin 126) : listed (refPC j) (instructions (j.val%42) fullCore) := by
  have step (i : Fin 126) (hi : 42 ≤ i.val) (prev : listed (refPC ⟨i.val-42,by omega⟩) (instructions ((i.val-42)%42) fullCore)) :
      listed (refPC i) (instructions (i.val%42) fullCore) := by
    obtain ⟨cmp,len,fit⟩:=chunkSites i hi
    rw [show (i.val-42)%42=i.val%42 by omega] at prev
    have b0:=chunkSites
    have fb:refPC ⟨i.val-42,by omega⟩+1002≤261754:=by unfold refPC at *;dsimp only at *;omega
    exact copyListed prev cmp (len.trans (fullLen _).symm) (by rw [fullLen];exact fit) (by rw [fullLen];exact fb)
  have base (i : Fin 126) (hi : i.val<42) : listed (refPC i) (instructions (i.val%42) fullCore) := by
    have e:=fastSound (exemplars ⟨i.val,hi⟩)
    have pc:refPC i=81981+1016*i.val:=by unfold refPC;omega
    rw [pc,Nat.mod_eq_of_lt hi];exact e
  by_cases h1:j.val<42
  · exact base j h1
  · by_cases h2:j.val<84
    · exact step j (by omega) (base _ (by dsimp only;omega))
    · exact step j (by omega) (step ⟨j.val-42,by omega⟩ (by dsimp only;omega) (base _ (by dsimp only;omega)))
theorem finishListed : ∀ j:Fin 126,listed (refPC j+1002) (instructions (j.val%42) (finishOps (j.val%42))) := by decide +kernel
theorem raggedListed : listed 210064 (instructions 0 raggedCore) ∧ listed 210760 (instructions 0 (finishOps 0)) := ⟨fastSound (by decide +kernel),by decide +kernel⟩
end CommitGolfCandidate.RungD.Tile
