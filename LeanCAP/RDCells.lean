import LeanCAP.RDTable
namespace LeanCAP.Scale.RD
open Cert Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def agree (k : Fin 21) := decide ((grid k).box (middle data) = some (vals k)) &&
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
end LeanCAP.Scale.RD
