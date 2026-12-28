import LeanCAP.CPath
import LeanCAP.BPath
namespace LeanCAP.PAL.CubicData
#guard !(chain G p0 [p2,p3])
#guard !(chain G p1 [p0])
#guard !(test G {p0 with lo := p0.hi, hi := p0.lo})
#guard !(test G {p0 with d := {p0.d with B := fun _ _ => 0}})
#guard !(link p0 {p1 with d := {p1.d with c := fun _ => 0}})
end LeanCAP.PAL.CubicData
namespace LeanCAP.PAL.BratuData
#guard !(link p0 p2)
#guard !(link p2 p1)
#guard !(test G {p1 with lo := p1.hi, hi := p1.lo})
end LeanCAP.PAL.BratuData
