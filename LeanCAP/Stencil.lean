import LeanCAP.Fixed
namespace LeanCAP.B16
open Fixed

structure Node (α : Type) where
  u : α
  v : α
  w : α
  z : α
  deriving Repr

/-- Previous and current nodes, and the accumulated input-domain checks. -/
structure State where
  prev : Node Box
  cur : Node Box
  ok : Bool
  deriving Repr

def advance (p : Box) (s : State) : State :=
  let a := s.prev
  let b := s.cur
  let e := Fixed.exp b.u
  let m := mul p e
  let r := fun x y f => sub (sub (add y y) x) f
  ⟨b,⟨r a.u b.u m,r a.v b.v (mul m b.v),
       r a.w b.w (mul m (add b.w (mul b.v b.v))),
       r a.z b.z (add e (mul m b.z))⟩,s.ok && safe b.u⟩

def scan (a p : Box) : ℕ → State
  | 0 => ⟨⟨point 0, point 0, point 0, point 0⟩,
           ⟨a, point 1, point 0, point 0⟩,true⟩
  | n+1 => advance p (scan a p n)

def an : ℤ := 22832555909489785219741226654842
def pn : ℤ := 1213667259000263590697088118168
def den : ℤ := 10^32
def around (n d : ℤ) : Box := ⟨(ratio (n-d) den).l,(ratio (n+d) den).h⟩
def center := scan (ratio an den) (ratio pn den) 16
def wide := scan (around an (10^22)) (around pn (10^10)) 16
def bounded (x : Box) (l h : ℤ) := decide (l*D ≤ x.l ∧ x.h ≤ h*D)
def tiny (x : Box) (m : ℤ) := decide (-D ≤ x.l*m ∧ x.h*m ≤ D)

def centerOK := center.ok && tiny center.cur.u (10^26) && tiny center.cur.v (10^15)
def wideOK := wide.ok && bounded wide.cur.w (-100) (-20) && bounded wide.cur.z (-200) (-100)
end LeanCAP.B16
