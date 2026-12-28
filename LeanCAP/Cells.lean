import LeanCAP.Table
import LeanCAP.Witness
import LeanCAP.Grid
namespace LeanCAP.Cert
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem cells : tableOK grid witness values slopes = true := by decide +kernel
end LeanCAP.Cert
