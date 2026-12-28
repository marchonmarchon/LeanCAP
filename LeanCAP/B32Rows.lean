import LeanCAP.B32Table
import LeanCAP.Columns
namespace LeanCAP.Scale.B32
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
theorem r21 : sparseRow data vals J cols 21 = true := by decide +kernel
theorem r22 : sparseRow data vals J cols 22 = true := by decide +kernel
theorem r23 : sparseRow data vals J cols 23 = true := by decide +kernel
theorem r24 : sparseRow data vals J cols 24 = true := by decide +kernel
theorem r25 : sparseRow data vals J cols 25 = true := by decide +kernel
theorem r26 : sparseRow data vals J cols 26 = true := by decide +kernel
theorem r27 : sparseRow data vals J cols 27 = true := by decide +kernel
theorem r28 : sparseRow data vals J cols 28 = true := by decide +kernel
theorem r29 : sparseRow data vals J cols 29 = true := by decide +kernel
theorem r30 : sparseRow data vals J cols 30 = true := by decide +kernel
theorem r31 : sparseRow data vals J cols 31 = true := by decide +kernel
theorem r32 : sparseRow data vals J cols 32 = true := by decide +kernel
theorem r33 : sparseRow data vals J cols 33 = true := by decide +kernel
theorem r34 : sparseRow data vals J cols 34 = true := by decide +kernel
theorem r35 : sparseRow data vals J cols 35 = true := by decide +kernel
theorem r36 : sparseRow data vals J cols 36 = true := by decide +kernel
theorem r37 : sparseRow data vals J cols 37 = true := by decide +kernel
theorem r38 : sparseRow data vals J cols 38 = true := by decide +kernel
theorem r39 : sparseRow data vals J cols 39 = true := by decide +kernel
theorem r40 : sparseRow data vals J cols 40 = true := by decide +kernel
theorem r41 : sparseRow data vals J cols 41 = true := by decide +kernel
theorem r42 : sparseRow data vals J cols 42 = true := by decide +kernel
theorem r43 : sparseRow data vals J cols 43 = true := by decide +kernel
theorem r44 : sparseRow data vals J cols 44 = true := by decide +kernel
theorem r45 : sparseRow data vals J cols 45 = true := by decide +kernel
theorem r46 : sparseRow data vals J cols 46 = true := by decide +kernel
theorem r47 : sparseRow data vals J cols 47 = true := by decide +kernel
theorem r48 : sparseRow data vals J cols 48 = true := by decide +kernel
theorem r49 : sparseRow data vals J cols 49 = true := by decide +kernel
theorem r50 : sparseRow data vals J cols 50 = true := by decide +kernel
theorem r51 : sparseRow data vals J cols 51 = true := by decide +kernel
theorem r52 : sparseRow data vals J cols 52 = true := by decide +kernel
theorem r53 : sparseRow data vals J cols 53 = true := by decide +kernel
theorem r54 : sparseRow data vals J cols 54 = true := by decide +kernel
theorem r55 : sparseRow data vals J cols 55 = true := by decide +kernel
theorem r56 : sparseRow data vals J cols 56 = true := by decide +kernel
theorem r57 : sparseRow data vals J cols 57 = true := by decide +kernel
theorem r58 : sparseRow data vals J cols 58 = true := by decide +kernel
theorem r59 : sparseRow data vals J cols 59 = true := by decide +kernel
theorem r60 : sparseRow data vals J cols 60 = true := by decide +kernel
theorem r61 : sparseRow data vals J cols 61 = true := by decide +kernel
theorem r62 : sparseRow data vals J cols 62 = true := by decide +kernel
theorem r63 : sparseRow data vals J cols 63 = true := by decide +kernel
theorem r64 : sparseRow data vals J cols 64 = true := by decide +kernel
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
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact r42
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact r52
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63
  · exact r64
end LeanCAP.Scale.B32
