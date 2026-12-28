import LeanCAP.Table
import LeanCAP.Witness
import LeanCAP.Grid
namespace LeanCAP.Cert
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row0 : fastRow witness values slopes 0 = true := by decide +kernel
theorem row1 : fastRow witness values slopes 1 = true := by decide +kernel
theorem row2 : fastRow witness values slopes 2 = true := by decide +kernel
theorem row3 : fastRow witness values slopes 3 = true := by decide +kernel
theorem row4 : fastRow witness values slopes 4 = true := by decide +kernel
theorem row5 : fastRow witness values slopes 5 = true := by decide +kernel
theorem row6 : fastRow witness values slopes 6 = true := by decide +kernel
theorem row7 : fastRow witness values slopes 7 = true := by decide +kernel
theorem row8 : fastRow witness values slopes 8 = true := by decide +kernel
theorem row9 : fastRow witness values slopes 9 = true := by decide +kernel
theorem row10 : fastRow witness values slopes 10 = true := by decide +kernel
theorem row11 : fastRow witness values slopes 11 = true := by decide +kernel
theorem row12 : fastRow witness values slopes 12 = true := by decide +kernel
theorem row13 : fastRow witness values slopes 13 = true := by decide +kernel
theorem row14 : fastRow witness values slopes 14 = true := by decide +kernel
theorem row15 : fastRow witness values slopes 15 = true := by decide +kernel
theorem row16 : fastRow witness values slopes 16 = true := by decide +kernel
theorem row17 : fastRow witness values slopes 17 = true := by decide +kernel
theorem row18 : fastRow witness values slopes 18 = true := by decide +kernel
theorem row19 : fastRow witness values slopes 19 = true := by decide +kernel
theorem row20 : fastRow witness values slopes 20 = true := by decide +kernel
theorem row21 : fastRow witness values slopes 21 = true := by decide +kernel
theorem row22 : fastRow witness values slopes 22 = true := by decide +kernel
theorem row23 : fastRow witness values slopes 23 = true := by decide +kernel
theorem row24 : fastRow witness values slopes 24 = true := by decide +kernel
theorem row25 : fastRow witness values slopes 25 = true := by decide +kernel
theorem row26 : fastRow witness values slopes 26 = true := by decide +kernel
theorem row27 : fastRow witness values slopes 27 = true := by decide +kernel
theorem row28 : fastRow witness values slopes 28 = true := by decide +kernel
theorem row29 : fastRow witness values slopes 29 = true := by decide +kernel
theorem row30 : fastRow witness values slopes 30 = true := by decide +kernel
theorem row31 : fastRow witness values slopes 31 = true := by decide +kernel
theorem row32 : fastRow witness values slopes 32 = true := by decide +kernel
theorem rows : allF (fastRow witness values slopes) = true := by
  apply every
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
end LeanCAP.Cert
