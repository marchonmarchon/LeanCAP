import LeanCAP.GraphCount
import LeanCAP.Atlas
namespace LeanCAP.Run.R0a4bf357c802310dbfa5bf1899739ff61db3eaa76ad8bf1c577bdab5eab023c9
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 2 := ![(plus (times (const (1000000)) (plus (var 1) (times (const (-1)) (times (var 0) (var 0))))) (plus (plus (times (const (1000000)) (times (var 0) (var 1))) (times (const (-1)) (var 0))) (times (const (1000000)) (times (const (16)) (var 2))))), (plus (times (const (1000000)) (plus (var 1) (times (const (-1)) (times (var 0) (var 0))))) (times (const (-1)) (plus (plus (times (const (1000000)) (times (var 0) (var 1))) (times (const (-1)) (var 0))) (times (const (1000000)) (times (const (16)) (var 2))))))]
noncomputable def original (x : Vec 3) : Vec 2 :=
  ![(((x 1)+(((-1 : ℝ) / 1)*((x 0)*(x 0))))+((((x 0)*(x 1))+(((-1 : ℝ) / 1000000)*(x 0)))+(((16 : ℝ) / 1)*(x 2)))), (((x 1)+(((-1 : ℝ) / 1)*((x 0)*(x 0))))+(((-1 : ℝ) / 1)*((((x 0)*(x 1))+(((-1 : ℝ) / 1000000)*(x 0)))+(((16 : ℝ) / 1)*(x 2)))))]
def scale : Fin 2 → ℕ := ![1000000, 1000000]

theorem translation (x : Vec 3) (i : Fin 2) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 3) (i : Fin 2) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]


open LeanCAP.Atlas LeanCAP.PAL LeanCAP.Fixed Set
def p0 : Chart 2 := ⟨(times (const (1024)) (var 0)),⟨⟨![0, 0, 0],![![0, 0, 113078212145816597093331040047546785012958969400039613319782796882727665664], ![57896044618658097711785492504343953926634992332820282019728792003956565, 57896044618658097711785492504343953926634992332820282019728792003956565, 0], ![3618502788666131106986593281521497120414687020801267626233049500247285, -3618502788666131106986593281521497120414687020801267626233049500247285, 7067388259113537318333190002971674063309935587502475832486424805170]],6947525354238971725414259100521274471196199079938433842367455040474787778396⟩,-1517710072051347872378345139419955709089962806986257744687969948915169867218974,1517710072051347872378345139419955709089962806986257744687969948915169867218974⟩⟩
def rp0 : Fin 3 → Box := ![⟨-1000000,3000004⟩, ⟨-3000003,1000002⟩, ⟨0,1⟩]
def jp0 : Fin 3 → Fin 3 → Box := ![![⟨-20842691854806152492438200872548832101496450509799967167666404579008371248319639936,20842460270627677860047353730578814725680743969830635886538325663840355422064360072⟩, ⟨108844563883077223698156725908166633382073785585702130197090128967438341861538000000,122739614591555167148985244109209182324466183745578997881825039048387917418338000008⟩, ⟨1852673427797059126777135760139006525652319754650249024631321344126610074238974000000,1852673427797059126777135760139006525652319754650249024631321344126610074238982000008⟩], ![⟨-20842460270627677860047353730578814725680743969830635886538325663840355422064360070,20842691854806152492438200872548832101496450509799967167666404579008371248319639940⟩, ⟨108844563883077223698156725908166633382073785585702130197090128967438341861533999994,122739614591555167148985244109209182324466183745578997881825039048387917418334000004⟩, ⟨-1852673427797059126777135760139006525652319754650249024631321344126610074238982000006,-1852673427797059126777135760139006525652319754650249024631321344126610074238973999996⟩], ![⟨118571099379011784113736688648896417641748464297615937576404566024103044751294464,118571099379011784113736688648896417641748464297615937576404566024103044751294466⟩, ⟨0,0⟩, ⟨0,0⟩]]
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
def w0 : Data 5 := ⟨![-66852593891193673711592939029082256448473667859554229807338111371513529405, 38597363079105398474523661669562635951089994888546854679819194669304377, 115792089237316195423570985008687907853269984665640564039457584007913129639936, -133705187782387347423185878058164512896947335719108459614676222743027058809, -2785524745466403071316372459545094018686402827481426241972421307146],![![16713148472798418427898234757270564112118416964888557451834527842878382351, 16713148472798418427898234757270564112118416964888557451834527842878382351, -16722797813568194777516865672687954771106189463610694165504482641545708445, 16703499132028642078279603841853173453130644466166420738164573044211056257, 0], ![38597363079105398474523661669562635951089994888546854679819194669304377, 38597363079105398474523661669562635951089994888546854679819194669304377, 19309823638534564849547096324619498351619743055583353044877487019880774, -19287539440570833624976565344943137599470251832963501634941707649423603, 0], ![0, 0, 0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![33426296945596836855796469514541128224236833929777114903669055685756764702, 33426296945596836855796469514541128224236833929777114903669055685756764702, -33387699582517731457321945852871565588285743934888568048989236491087460326, 33464894308675942254270993176210690860187923924665661758348874880426069079, -133705187782387347423185878058164512896947335719108459614676222743027058809], ![3620591932225230909290080560866155940928701822921878695914528816227645, -3616413645107031304683106002176838299900672218680656556551570184266926, 0, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked0 : check (augment model 0) w0 = true := by decide +kernel
theorem isolated0 :
    ∃! z : Vec 5, z ∈ closedBall (Cert.center w0) (dec w0.r) ∧
      sys (augment model 0) z = 0 ∧ base 2 z ∈ region model pieces ∧
      p0.phase.real.eval (base 2 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 2) (base 2 z) (vel 2 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 2 z)) = base 2 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked0 (by decide +kernel)
#print axioms isolated0
def w1 : Data 5 := ⟨![66852593891193673711592939029082256448473667859554229807338111371513529405, 38597363079105398474523661669562635951089994888546854679819194669304377, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 133705187782387347423185878058164512896947335719108459614676222743027058809, 2785524745466403071316372459545094018686402827481426241972421307146],![![-16713148472798418427898234757270564112118416964888557451834527842878382351, -16713148472798418427898234757270564112118416964888557451834527842878382351, 16703499132028642078279603841853173453130644466166420738164573044211056257, -16722797813568194777516865672687954771106189463610694165504482641545708445, 0], ![38597363079105398474523661669562635951089994888546854679819194669304377, 38597363079105398474523661669562635951089994888546854679819194669304377, 19287539440570833624976565344943137599470251832963501634941707649423603, -19309823638534564849547096324619498351619743055583353044877487019880774, 0], ![0, 0, 0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-33426296945596836855796469514541128224236833929777114903669055685756764702, -33426296945596836855796469514541128224236833929777114903669055685756764702, 33464894308675942254270993176210690860187923924665661758348874880426069079, -33387699582517731457321945852871565588285743934888568048989236491087460326, 133705187782387347423185878058164512896947335719108459614676222743027058809], ![3616413645107031304683106002176838299900672218680656556551570184266926, -3620591932225230909290080560866155940928701822921878695914528816227645, 0, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked1 : check (augment model 0) w1 = true := by decide +kernel
theorem isolated1 :
    ∃! z : Vec 5, z ∈ closedBall (Cert.center w1) (dec w1.r) ∧
      sys (augment model 0) z = 0 ∧ base 2 z ∈ region model pieces ∧
      p0.phase.real.eval (base 2 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 2) (base 2 z) (vel 2 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 2 z)) = base 2 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked1 (by decide +kernel)
#print axioms isolated1
theorem separate0_1 (x y : Vec 5)
    (hx : x ∈ closedBall (Cert.center w0) (dec w0.r))
    (hy : y ∈ closedBall (Cert.center w1) (dec w1.r)) :
    base 2 x ≠ base 2 y := by
  intro eq
  have e := congrFun eq (0 : Fin 2).castSucc
  simp only [basel,basep] at e
  have a := (wide_ok hx (left (0 : Fin 2))).2
  have b := (wide_ok hy (left (0 : Fin 2))).1
  norm_num [val,wide,w0,w1,D,left] at a b e
  linarith
noncomputable def curve (t : ℝ) := ((-1 : ℝ) / 16) * t^3 + ((1 : ℝ) / 16000000) * t^1
noncomputable def path (t : ℝ) : Vec 3 := ![t, ((1 : ℝ) / 1) * t^2, curve t]

theorem graphExact (x : Vec 3) : original x = 0 ↔ x = path (x 0) := by
  constructor
  · intro h
    have e1 : x 1 = path (x 0) 1 := by
      have row0 := congrFun h 0
      simp [original] at row0
      have row1 := congrFun h 1
      simp [original] at row1
      simp [path,curve]
      linarith only [row0, row1]
    have e2 : x 2 = path (x 0) 2 := by
      have row0 := congrFun h 0
      simp [original] at row0
      try simp only [e1] at row0
      try simp [path,curve] at row0
      have row1 := congrFun h 1
      simp [original] at row1
      try simp only [e1] at row1
      try simp [path,curve] at row1
      simp [path,curve]
      linarith only [row0, row1]
    funext i
    fin_cases i
    · rfl
    · exact e1
    · exact e2
  · intro h
    conv => lhs; arg 1; rw [h]
    funext i
    fin_cases i <;> simp [original,path,curve] <;> ring

theorem slope (t : ℝ) : deriv curve t = ((-3 : ℝ) / 16) * t^2 + ((1 : ℝ) / 16000000) * t^0 := by
  unfold curve
  refine Eq.trans ((((hasDerivAt_id' t).pow 3).const_mul ((-1 : ℝ) / 16)).add (((hasDerivAt_id' t).pow 1).const_mul ((1 : ℝ) / 16000000))).deriv ?_
  ring

theorem curvature (t : ℝ) : deriv (deriv curve) t = ((-3 : ℝ) / 8) * t^1 := by
  rw [show deriv curve = fun u => ((-3 : ℝ) / 16) * u^2 + ((1 : ℝ) / 16000000) * u^0 from funext slope]
  refine Eq.trans ((((hasDerivAt_id' t).pow 2).const_mul ((-3 : ℝ) / 16)).add (((hasDerivAt_id' t).pow 0).const_mul ((1 : ℝ) / 16000000))).deriv ?_
  ring

theorem simple (t : ℝ) (h : deriv curve t = 0) : deriv (deriv curve) t ≠ 0 := by
  intro e
  have bez : (((16000000 : ℝ) / 1) * t^0) * deriv curve t +
      (((-8000000 : ℝ) / 1) * t^1) * deriv (deriv curve) t = 1 := by
    rw [curvature,slope]
    ring
  rw [h,e] at bez
  norm_num at bez

theorem critical (t : ℝ) (k : Fin 2) (v : Vec 3)
    (h : TurnAt (border model k) (par 2) (path t) v) : deriv curve t = 0 := by
  have ds : DifferentiableAt ℝ path t := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [path,curve] <;> fun_prop
  have sol (s : ℝ) : (border model k (path s)).1 = 0 := by
    funext i
    apply (sameZeros _ i).mpr
    exact congrFun ((graphExact (path s)).mpr rfl) i
  exact GraphCount.critical_of_turn ds.hasDerivAt sol h

theorem exactCount :
    ∃ S : Finset ℝ, S.card = 2 ∧
      (∀ t, deriv curve t = 0 ↔ t ∈ S) ∧
      (∀ t ∈ S, path t ∈ region model pieces ∧ deriv (deriv curve) t ≠ 0 ∧
        ∃ k v, TurnAt (border model k) (par 2) (path t) v) := by
  classical
  obtain ⟨z0,⟨hz0,_,mem0,_,turn0,_⟩,_⟩ := isolated0
  let t0 := base 2 z0 0
  have eq0 : base 2 z0 = path t0 := (graphExact _).mp (branch.2.1 _ mem0)
  rw [eq0] at mem0 turn0
  have root0 := critical t0 0 _ turn0
  obtain ⟨z1,⟨hz1,_,mem1,_,turn1,_⟩,_⟩ := isolated1
  let t1 := base 2 z1 0
  have eq1 : base 2 z1 = path t1 := (graphExact _).mp (branch.2.1 _ mem1)
  rw [eq1] at mem1 turn1
  have root1 := critical t1 0 _ turn1
  have ne0_1 : t0 ≠ t1 := by
    intro e
    exact separate0_1 _ _ hz0 hz1 (eq0.trans ((congrArg path e).trans eq1.symm))
  let S : Finset ℝ := {t0, t1}
  have card : S.card = 2 := by
    have no0 : t0 ∉ ({t1} : Finset ℝ) := by simp [ne0_1]
    unfold S
    rw [Finset.card_insert_of_notMem no0]
    simp
  have back : ∀ t ∈ S, deriv curve t = 0 ∧ path t ∈ region model pieces ∧
      deriv (deriv curve) t ≠ 0 ∧ ∃ k v, TurnAt (border model k) (par 2) (path t) v := by
    intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨root0,mem0,simple _ root0,0,_,turn0⟩
    · exact ⟨root1,mem1,simple _ root1,0,_,turn1⟩
  refine ⟨S,card,?_,fun t ht => (back t ht).2⟩
  let q : Polynomial ℝ := Polynomial.C ((-3 : ℝ) / 16) * Polynomial.X^2 + Polynomial.C ((1 : ℝ) / 16000000) * Polynomial.X^0
  apply GraphCount.exhaust q (deriv curve) S
  · intro t
    rw [slope]
    simp [q]
    <;> ring
  · exact ⟨0,by norm_num [slope]⟩
  · rw [card]
    unfold q
    compute_degree
    <;> norm_num
  · exact fun t ht => (back t ht).1
#print axioms graphExact
#print axioms exactCount
end LeanCAP.Run.R0a4bf357c802310dbfa5bf1899739ff61db3eaa76ad8bf1c577bdab5eab023c9
