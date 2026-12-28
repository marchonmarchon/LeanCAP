import LeanCAP.B32Table
namespace LeanCAP.Scale.B32
open Cert Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def agree (k : Fin 65) := decide ((grid k).box (middle data) = some (vals k)) &&
  allF fun j => decide (jac (grid k) data j = some (J k j))
theorem c0 : agree 0 = true := by decide +kernel
theorem c1 : agree 1 = true := by decide +kernel
theorem c2 : agree 2 = true := by decide +kernel
theorem c3 : agree 3 = true := by decide +kernel
theorem c4 : agree 4 = true := by decide +kernel
theorem c5 : agree 5 = true := by decide +kernel
theorem c6 : agree 6 = true := by decide +kernel
theorem c7 : agree 7 = true := by decide +kernel
theorem c8 : agree 8 = true := by decide +kernel
theorem c9 : agree 9 = true := by decide +kernel
theorem c10 : agree 10 = true := by decide +kernel
theorem c11 : agree 11 = true := by decide +kernel
theorem c12 : agree 12 = true := by decide +kernel
theorem c13 : agree 13 = true := by decide +kernel
theorem c14 : agree 14 = true := by decide +kernel
theorem c15 : agree 15 = true := by decide +kernel
theorem c16 : agree 16 = true := by decide +kernel
theorem c17 : agree 17 = true := by decide +kernel
theorem c18 : agree 18 = true := by decide +kernel
theorem c19 : agree 19 = true := by decide +kernel
theorem c20 : agree 20 = true := by decide +kernel
theorem c21 : agree 21 = true := by decide +kernel
theorem c22 : agree 22 = true := by decide +kernel
theorem c23 : agree 23 = true := by decide +kernel
theorem c24 : agree 24 = true := by decide +kernel
theorem c25 : agree 25 = true := by decide +kernel
theorem c26 : agree 26 = true := by decide +kernel
theorem c27 : agree 27 = true := by decide +kernel
theorem c28 : agree 28 = true := by decide +kernel
theorem c29 : agree 29 = true := by decide +kernel
theorem c30 : agree 30 = true := by decide +kernel
theorem c31 : agree 31 = true := by decide +kernel
theorem c32 : agree 32 = true := by decide +kernel
theorem c33 : agree 33 = true := by decide +kernel
theorem c34 : agree 34 = true := by decide +kernel
theorem c35 : agree 35 = true := by decide +kernel
theorem c36 : agree 36 = true := by decide +kernel
theorem c37 : agree 37 = true := by decide +kernel
theorem c38 : agree 38 = true := by decide +kernel
theorem c39 : agree 39 = true := by decide +kernel
theorem c40 : agree 40 = true := by decide +kernel
theorem c41 : agree 41 = true := by decide +kernel
theorem c42 : agree 42 = true := by decide +kernel
theorem c43 : agree 43 = true := by decide +kernel
theorem c44 : agree 44 = true := by decide +kernel
theorem c45 : agree 45 = true := by decide +kernel
theorem c46 : agree 46 = true := by decide +kernel
theorem c47 : agree 47 = true := by decide +kernel
theorem c48 : agree 48 = true := by decide +kernel
theorem c49 : agree 49 = true := by decide +kernel
theorem c50 : agree 50 = true := by decide +kernel
theorem c51 : agree 51 = true := by decide +kernel
theorem c52 : agree 52 = true := by decide +kernel
theorem c53 : agree 53 = true := by decide +kernel
theorem c54 : agree 54 = true := by decide +kernel
theorem c55 : agree 55 = true := by decide +kernel
theorem c56 : agree 56 = true := by decide +kernel
theorem c57 : agree 57 = true := by decide +kernel
theorem c58 : agree 58 = true := by decide +kernel
theorem c59 : agree 59 = true := by decide +kernel
theorem c60 : agree 60 = true := by decide +kernel
theorem c61 : agree 61 = true := by decide +kernel
theorem c62 : agree 62 = true := by decide +kernel
theorem c63 : agree 63 = true := by decide +kernel
theorem c64 : agree 64 = true := by decide +kernel
theorem cells : tableOK grid data vals J = true := by
  apply every
  intro i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
end LeanCAP.Scale.B32
