import LeanCAP.BPath
namespace LeanCAP.PAL.BratuData
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem good0 : test G p0 = true := by decide +kernel
theorem good1 : test G p1 = true := by decide +kernel
theorem good2 : test G p2 = true := by decide +kernel
theorem edge0 : link p0 p1 = true := by decide +kernel
theorem edge1 : link p1 p2 = true := by decide +kernel
theorem accepted : chain G p0 rest = true := by
  simp only [rest,chain,good0,good1,good2,edge0,edge1,Bool.and_self]
end LeanCAP.PAL.BratuData
