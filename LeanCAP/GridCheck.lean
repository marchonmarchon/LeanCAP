import LeanCAP.Cells
import LeanCAP.Rows
namespace LeanCAP.Cert
theorem verified : check grid witness = true :=
  cached (by decide +kernel) cells rows
end LeanCAP.Cert
