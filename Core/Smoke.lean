import Trusted
open Trusted
set_option maxHeartbeats 2000000
theorem ok : Certified "0 1 0 1 : x c -1 3 * ; y c -2 5 *" .stable := by
  apply sound
  decide +kernel
#print axioms ok
