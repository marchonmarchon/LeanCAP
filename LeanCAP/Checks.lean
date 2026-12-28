import LeanCAP.Stencil
namespace LeanCAP.B16
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem centerCert : centerOK = true := by decide +kernel
theorem wideCert : wideOK = true := by decide +kernel
end LeanCAP.B16
