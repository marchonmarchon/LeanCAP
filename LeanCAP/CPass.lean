import LeanCAP.CPath
namespace LeanCAP.PAL.CubicData
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem accepted : chain G p0 rest = true := by decide +kernel
end LeanCAP.PAL.CubicData
