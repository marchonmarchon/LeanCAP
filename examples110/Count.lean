import LeanCAP.Atlas
namespace LeanCAP.Run.Rc7cadec91117b7c42f6d833652802acb6a70e7b0a4b23d734e95c2f579ff831c
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (plus (times (const (4)) (times (times (plus (times (const (500)) (var 0)) (const (-3))) (plus (times (const (500)) (var 0)) (const (-3)))) (plus (times (const (500)) (var 0)) (const (-3))))) (times (const (-3)) (plus (times (const (500)) (var 0)) (const (-3))))) (times (const (500000000)) (times (const (-1)) (var 1))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((((x 0)+((-3 : ℝ) / 500))*((x 0)+((-3 : ℝ) / 500)))*((x 0)+((-3 : ℝ) / 500)))+(((-3 : ℝ) / 1000000)*((x 0)+((-3 : ℝ) / 500))))+(((-1 : ℝ) / 1)*(x 1)))]
def scale : Fin 1 → ℕ := ![500000000]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]


open LeanCAP.Atlas LeanCAP.PAL LeanCAP.Fixed Set
def p0 : Chart 1 := ⟨(times (const (1024)) (var 0)),⟨⟨![0, -22926833668988606693867055031720205754947456963796831679812601633566800],![![0, 113078212145816597093331040047546785012958969400039613319782796882727665664], ![-231584178474632390847141970017375815706539969331281128078915168015826, 11873212275310742694799759204992412426360691787004159398577193672686405]],6947525354238971725414259100521274471196199079938433842367455040474787778396⟩,-1517710063684974133652235427042938357132785940373433980108068853688321038360145,1517710063684974133652235427042938357132785940373433980108068853688321038360145⟩⟩
def rp0 : Fin 2 → Box := ![⟨165646321,665646447⟩, ⟨0,1⟩]
def jp0 : Fin 2 → Fin 2 → Box := ![![⟨-619198197196548355027545842333958587245361242999512916200999430482315460749529181394,756411822942768046604477459569253758051486174828296984587756667531692519373850268146⟩, ⟨-57896044618658097711785492504343953926634992332820282019728792003956564819968000021390,-57896044618658097711785492504343953926634992332820282019728792003956564819966999973858⟩], ![⟨118571099379011784113736688648896417641748464297615937576404566024103044751294464,118571099379011784113736688648896417641748464297615937576404566024103044751294466⟩, ⟨0,0⟩]]
theorem okp0 : good model p0 = true :=
  cachedTest (G := graph model p0) (C := p0.p) (r := rp0) (J := jp0) (by decide +kernel) (by decide +kernel)
def pieces := [p0]
theorem validPath : Valid model pieces := LeanCAP.Atlas.first okp0
theorem branch : IsConnected (region model pieces) ∧
    (∀ x ∈ region model pieces, original x = 0) ∧
    ∀ a ∈ pieces, ∃ u, Tracks (graph model a) a.p u ∧ InjOn u (span a.p) ∧
      arc model a = u '' span a.p := by
  refine ⟨validPath.conn,?_,fun a h => traces (validPath.checks a h)⟩
  rintro x ⟨a,_,hx⟩
  funext i
  exact (sameZeros x i).mp (hx.1 i)
#print axioms branch
def w0 : Data 3 := ⟨![578960446186580977117854925043439539266349923328202820197287920039565648200, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 231584178474632390847141970017375815706539969331281128078915168015826],![![0, -38597363079105398474523661669562635951089994888546854679819194669304377, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-231584178474632390847141970017375815706539969331281128078915168015826, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked0 : check (augment model 0) w0 = true := by decide +kernel
theorem isolated0 :
    ∃! z : Vec 3, z ∈ closedBall (Cert.center w0) (dec w0.r) ∧
      sys (augment model 0) z = 0 ∧ base 1 z ∈ region model pieces ∧
      p0.phase.real.eval (base 1 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 1) (base 1 z) (vel 1 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 1 z)) = base 1 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked0 (by decide +kernel)
#print axioms isolated0
def w1 : Data 3 := ⟨![810544624661213367964996895060815354972889892659483948276203088055391907480, 115792089237316195423570985008687907853269984665640564039457584007913129639936, -231584178474632390847141970017375815706539969331281128078915168015826],![![0, 38597363079105398474523661669562635951089994888546854679819194669304377, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-231584178474632390847141970017375815706539969331281128078915168015826, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked1 : check (augment model 0) w1 = true := by decide +kernel
theorem isolated1 :
    ∃! z : Vec 3, z ∈ closedBall (Cert.center w1) (dec w1.r) ∧
      sys (augment model 0) z = 0 ∧ base 1 z ∈ region model pieces ∧
      p0.phase.real.eval (base 1 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 1) (base 1 z) (vel 1 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 1 z)) = base 1 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked1 (by decide +kernel)
#print axioms isolated1
theorem separate0_1 (x y : Vec 3)
    (hx : x ∈ closedBall (Cert.center w0) (dec w0.r))
    (hy : y ∈ closedBall (Cert.center w1) (dec w1.r)) :
    base 1 x ≠ base 1 y := by
  intro eq
  have e := congrFun eq (0 : Fin 1).castSucc
  simp only [basel,basep] at e
  have a := (wide_ok hx (left (0 : Fin 1))).2
  have b := (wide_ok hy (left (0 : Fin 1))).1
  norm_num [val,wide,w0,w1,D,left] at a b e
  linarith
noncomputable def curve (t : ℝ) := ((1 : ℝ) / 1) * t^3 + ((-9 : ℝ) / 500) * t^2 + ((21 : ℝ) / 200000) * t^1 + ((-99 : ℝ) / 500000000) * t^0
theorem graphExact (x p : ℝ) : original ![x,p] 0 = 0 ↔ p = curve x := by
  simp only [original,curve,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor <;> intro h <;> linarith
theorem slope (t : ℝ) : deriv curve t = ((3 : ℝ) / 1) * t^2 + ((-9 : ℝ) / 250) * t^1 + ((21 : ℝ) / 200000) * t^0 := by
  unfold curve
  refine Eq.trans ((((((hasDerivAt_id' t).pow 3).const_mul ((1 : ℝ) / 1)).add (((hasDerivAt_id' t).pow 2).const_mul ((-9 : ℝ) / 500))).add (((hasDerivAt_id' t).pow 1).const_mul ((21 : ℝ) / 200000))).add (((hasDerivAt_id' t).pow 0).const_mul ((-99 : ℝ) / 500000000))).deriv ?_
  ring
theorem curvature (t : ℝ) : deriv (deriv curve) t = ((6 : ℝ) / 1) * t^1 + ((-9 : ℝ) / 250) * t^0 := by
  rw [show deriv curve = fun u => ((3 : ℝ) / 1) * u^2 + ((-9 : ℝ) / 250) * u^1 + ((21 : ℝ) / 200000) * u^0 from funext slope]
  refine Eq.trans (((((hasDerivAt_id' t).pow 2).const_mul ((3 : ℝ) / 1)).add (((hasDerivAt_id' t).pow 1).const_mul ((-9 : ℝ) / 250))).add (((hasDerivAt_id' t).pow 0).const_mul ((21 : ℝ) / 200000))).deriv ?_
  ring
theorem factor (t : ℝ) : deriv curve t = ((3 : ℝ) / 1) * (t - ((1 : ℝ) / 200)) * (t - ((7 : ℝ) / 1000)) := by
  rw [slope]
  ring
theorem member0 : ![((1 : ℝ) / 200),curve ((1 : ℝ) / 200)] ∈ region model pieces := by
  refine ⟨p0,by simp [pieces],?_,?_,?_⟩
  · intro j
    apply (sameZeros _ j).mpr
    fin_cases j
    exact (graphExact _ _).mpr rfl
  · unfold inBox
    rw [mem_closedBall, dist_pi_le_iff (by norm_num [p0,dec,D])]
    intro j
    fin_cases j <;> norm_num [curve,p0,Cert.center,dec,D,Real.dist_eq,abs_le]
  · norm_num [curve,p0,span,real,Formula.eval,dec,D]
theorem member1 : ![((7 : ℝ) / 1000),curve ((7 : ℝ) / 1000)] ∈ region model pieces := by
  refine ⟨p0,by simp [pieces],?_,?_,?_⟩
  · intro j
    apply (sameZeros _ j).mpr
    fin_cases j
    exact (graphExact _ _).mpr rfl
  · unfold inBox
    rw [mem_closedBall, dist_pi_le_iff (by norm_num [p0,dec,D])]
    intro j
    fin_cases j <;> norm_num [curve,p0,Cert.center,dec,D,Real.dist_eq,abs_le]
  · norm_num [curve,p0,span,real,Formula.eval,dec,D]
theorem critical (t : ℝ) : deriv curve t = 0 ↔ t = ((1 : ℝ) / 200) ∨ t = ((7 : ℝ) / 1000) := by
  rw [factor]
  norm_num [mul_eq_zero,sub_eq_zero,or_assoc]
theorem exactCount :
    ∃ S : Finset ℝ, S.card = 2 ∧
      (∀ t, (![t,curve t] ∈ region model pieces ∧ deriv curve t = 0) ↔ t ∈ S) ∧
      (∀ t ∈ S, deriv (deriv curve) t ≠ 0) := by
  classical
  let S : Finset ℝ := {((1 : ℝ) / 200), ((7 : ℝ) / 1000)}
  have back : ∀ t ∈ S, ![t,curve t] ∈ region model pieces ∧ deriv curve t = 0 ∧
      deriv (deriv curve) t ≠ 0 := by
    intro t h
    unfold S at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨member0,by norm_num [factor],by norm_num [curvature]⟩
    · exact ⟨member1,by norm_num [factor],by norm_num [curvature]⟩
  refine ⟨S,by norm_num [S,Finset.card_insert_of_notMem],?_,fun t h => (back t h).2.2⟩
  intro t
  constructor
  · rintro ⟨hm,h⟩
    rw [critical] at h
    unfold S
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · intro h
    exact ⟨(back t h).1,(back t h).2.1⟩
#print axioms graphExact
#print axioms exactCount
end LeanCAP.Run.Rc7cadec91117b7c42f6d833652802acb6a70e7b0a4b23d734e95c2f579ff831c
