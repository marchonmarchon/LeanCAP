import LeanCAP.RDTable
import LeanCAP.Columns
namespace LeanCAP.Scale.RD
open Cert Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem pattern_ok : colOK J cols = true := by decide +kernel
theorem r0 : sparseRow data vals J cols 0 = true := by decide +kernel
theorem r1 : sparseRow data vals J cols 1 = true := by decide +kernel
theorem r2 : sparseRow data vals J cols 2 = true := by decide +kernel
theorem r3 : sparseRow data vals J cols 3 = true := by decide +kernel
theorem r4 : sparseRow data vals J cols 4 = true := by decide +kernel
theorem r5 : sparseRow data vals J cols 5 = true := by decide +kernel
theorem r6 : sparseRow data vals J cols 6 = true := by decide +kernel
theorem r7 : sparseRow data vals J cols 7 = true := by decide +kernel
theorem r8 : sparseRow data vals J cols 8 = true := by decide +kernel
theorem r9 : sparseRow data vals J cols 9 = true := by decide +kernel
theorem r10 : sparseRow data vals J cols 10 = true := by decide +kernel
theorem r11 : sparseRow data vals J cols 11 = true := by decide +kernel
theorem r12 : sparseRow data vals J cols 12 = true := by decide +kernel
theorem r13 : sparseRow data vals J cols 13 = true := by decide +kernel
theorem r14 : sparseRow data vals J cols 14 = true := by decide +kernel
theorem r15 : sparseRow data vals J cols 15 = true := by decide +kernel
theorem r16 : sparseRow data vals J cols 16 = true := by decide +kernel
theorem r17 : sparseRow data vals J cols 17 = true := by decide +kernel
theorem r18 : sparseRow data vals J cols 18 = true := by decide +kernel
theorem r19 : sparseRow data vals J cols 19 = true := by decide +kernel
theorem r20 : sparseRow data vals J cols 20 = true := by decide +kernel
theorem rows : allF (sparseRow data vals J cols) = true := by
  apply every
  intro i
  fin_cases i
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
end LeanCAP.Scale.RD
