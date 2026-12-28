import LeanCAP.GraphCount
import LeanCAP.Atlas
namespace LeanCAP.Run.R39073db50530be26852fb0324f7c79124a234062402b6e4db1d8bae5405f1e24
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (plus (times (const (2000)) (plus (times (const (5000)) (times (times (var 0) (var 0)) (times (var 0) (var 0)))) (times (const (-1)) (times (var 0) (var 0))))) (times (const (1)) (var 0))) (times (const (10000000)) (times (const (-1)) (var 1))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((((x 0)*(x 0))*((x 0)*(x 0)))+(((-1 : ℝ) / 5000)*((x 0)*(x 0))))+(((1 : ℝ) / 10000000)*(x 0)))+(((-1 : ℝ) / 1)*(x 1)))]
def scale : Fin 1 → ℕ := ![10000000]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]


open LeanCAP.Atlas LeanCAP.PAL LeanCAP.Fixed Set
def p0 : Chart 1 := ⟨(times (const (1024)) (var 0)),⟨⟨![0, 0],![![0, 113078212145816597093331040047546785012958969400039613319782796882727665664], ![-11579208923731619542357098500868790785326998466564056403945758400791313, 11307821214581659709333104004754678501295896940003961331978279688273]],6947525354238971725414259100521274471196199079938433842367455040474787778396⟩,-1517710072051343248105469358008604994368231995728951023584747211688064125295613,1517710072051343248105469358008604994368231995728951023584747211688064125295613⟩⟩
def rp0 : Fin 2 → Box := ![⟨-2000,20004003⟩, ⟨0,1⟩]
def jp0 : Fin 2 → Fin 2 → Box := ![![⟨-1028117960338130499165886775892139933829184193846222568106343888406260678083948064,1028349544516605131556733917862157309644890733815553849234422803574276504363231942⟩, ⟨-1157920892373161954235709850086879078532699846656405640394575840079131296399380004000,-1157920892373161954235709850086879078532699846656405640394575840079131296399319991994⟩], ![⟨118571099379011784113736688648896417641748464297615937576404566024103044751294464,118571099379011784113736688648896417641748464297615937576404566024103044751294466⟩, ⟨0,0⟩]]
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
def w0 : Data 3 := ⟨![-1172132207210736620204064282186782476888564073801310895803563836234638545184, 115792089237316195423570985008687907853269984665640564039457584007913129639936, -1274427854918264769476922593955383001933549044357649887135436608920166],![![0, 13956970470106346030321373123544349760368517995947854426906704558268248500, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-11579208923731619542357098500868790785326998466564056403945758400791313, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked0 : check (augment model 0) w0 = true := by decide +kernel
theorem isolated0 :
    ∃! z : Vec 3, z ∈ closedBall (Cert.center w0) (dec w0.r) ∧
      sys (augment model 0) z = 0 ∧ base 1 z ∈ region model pieces ∧
      p0.phase.real.eval (base 1 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 1) (base 1 z) (vel 1 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 1 z)) = base 1 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked0 (by decide +kernel)
#print axioms isolated0
def w1 : Data 3 := ⟨![28966148831788379980189801973578715147478898833918258814007143185109041014, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 1447853994768640390088136636852763738351932897256227140475045910344],![![0, -29002470064332669090203923451036982669614704078432544168973474433570619485, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-11579208923731619542357098500868790785326998466564056403945758400791313, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked1 : check (augment model 0) w1 = true := by decide +kernel
theorem isolated1 :
    ∃! z : Vec 3, z ∈ closedBall (Cert.center w1) (dec w1.r) ∧
      sys (augment model 0) z = 0 ∧ base 1 z ∈ region model pieces ∧
      p0.phase.real.eval (base 1 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 1) (base 1 z) (vel 1 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 1 z)) = base 1 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked1 (by decide +kernel)
#print axioms isolated1
def w2 : Data 3 := ⟨![1143166058378948240223874480213203761741085174967392636989556693049529504170, 115792089237316195423570985008687907853269984665640564039457584007913129639936, -1042861783822827779384585242855227918870202581852417620794190117148441],![![0, 15045499594226323059882550327492632909246186082484689742066769875302370985, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-11579208923731619542357098500868790785326998466564056403945758400791313, 0, 0]],95780971304118053647396689196894323976171195136475136⟩
theorem checked2 : check (augment model 0) w2 = true := by decide +kernel
theorem isolated2 :
    ∃! z : Vec 3, z ∈ closedBall (Cert.center w2) (dec w2.r) ∧
      sys (augment model 0) z = 0 ∧ base 1 z ∈ region model pieces ∧
      p0.phase.real.eval (base 1 z) ∈ Ioo (dec p0.p.lo) (dec p0.p.hi) ∧
      TurnAt (border model 0) (par 1) (base 1 z) (vel 1 z) ∧
      ∃ u, Tracks (graph model p0) p0.p u ∧ u (p0.phase.real.eval (base 1 z)) = base 1 z :=
  isolate (a := p0) validPath (by simp [pieces]) checked2 (by decide +kernel)
#print axioms isolated2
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
theorem separate0_2 (x y : Vec 3)
    (hx : x ∈ closedBall (Cert.center w0) (dec w0.r))
    (hy : y ∈ closedBall (Cert.center w2) (dec w2.r)) :
    base 1 x ≠ base 1 y := by
  intro eq
  have e := congrFun eq (0 : Fin 1).castSucc
  simp only [basel,basep] at e
  have a := (wide_ok hx (left (0 : Fin 1))).2
  have b := (wide_ok hy (left (0 : Fin 1))).1
  norm_num [val,wide,w0,w2,D,left] at a b e
  linarith
theorem separate1_2 (x y : Vec 3)
    (hx : x ∈ closedBall (Cert.center w1) (dec w1.r))
    (hy : y ∈ closedBall (Cert.center w2) (dec w2.r)) :
    base 1 x ≠ base 1 y := by
  intro eq
  have e := congrFun eq (0 : Fin 1).castSucc
  simp only [basel,basep] at e
  have a := (wide_ok hx (left (0 : Fin 1))).2
  have b := (wide_ok hy (left (0 : Fin 1))).1
  norm_num [val,wide,w1,w2,D,left] at a b e
  linarith
noncomputable def curve (t : ℝ) := ((1 : ℝ) / 1) * t^4 + ((-1 : ℝ) / 5000) * t^2 + ((1 : ℝ) / 10000000) * t^1
noncomputable def path (t : ℝ) : Vec 2 := ![t, curve t]

theorem graphExact (x : Vec 2) : original x = 0 ↔ x = path (x 0) := by
  constructor
  · intro h
    have e1 : x 1 = path (x 0) 1 := by
      have row := congrFun h 0
      simp [original] at row
      simp [path,curve] at row ⊢
      linarith only [row]
    funext i
    fin_cases i
    · rfl
    · exact e1
  · intro h
    conv => lhs; arg 1; rw [h]
    funext i
    fin_cases i <;> simp [original,path,curve] <;> ring

theorem slope (t : ℝ) : deriv curve t = ((4 : ℝ) / 1) * t^3 + ((-1 : ℝ) / 2500) * t^1 + ((1 : ℝ) / 10000000) * t^0 := by
  unfold curve
  refine Eq.trans (((((hasDerivAt_id' t).pow 4).const_mul ((1 : ℝ) / 1)).add (((hasDerivAt_id' t).pow 2).const_mul ((-1 : ℝ) / 5000))).add (((hasDerivAt_id' t).pow 1).const_mul ((1 : ℝ) / 10000000))).deriv ?_
  ring

theorem curvature (t : ℝ) : deriv (deriv curve) t = ((12 : ℝ) / 1) * t^2 + ((-1 : ℝ) / 2500) * t^0 := by
  rw [show deriv curve = fun u => ((4 : ℝ) / 1) * u^3 + ((-1 : ℝ) / 2500) * u^1 + ((1 : ℝ) / 10000000) * u^0 from funext slope]
  refine Eq.trans (((((hasDerivAt_id' t).pow 3).const_mul ((4 : ℝ) / 1)).add (((hasDerivAt_id' t).pow 1).const_mul ((-1 : ℝ) / 2500))).add (((hasDerivAt_id' t).pow 0).const_mul ((1 : ℝ) / 10000000))).deriv ?_
  ring

theorem simple (t : ℝ) (h : deriv curve t = 0) : deriv (deriv curve) t ≠ 0 := by
  intro e
  have bez : (((-720000000000 : ℝ) / 6373) * t^1 + ((-270000000 : ℝ) / 6373) * t^0) * deriv curve t +
      (((240000000000 : ℝ) / 6373) * t^2 + ((90000000 : ℝ) / 6373) * t^1 + ((-16000000 : ℝ) / 6373) * t^0) * deriv (deriv curve) t = 1 := by
    rw [curvature,slope]
    ring
  rw [h,e] at bez
  norm_num at bez

theorem critical (t : ℝ) (k : Fin 1) (v : Vec 2)
    (h : TurnAt (border model k) (par 1) (path t) v) : deriv curve t = 0 := by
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
    ∃ S : Finset ℝ, S.card = 3 ∧
      (∀ t, deriv curve t = 0 ↔ t ∈ S) ∧
      (∀ t ∈ S, path t ∈ region model pieces ∧ deriv (deriv curve) t ≠ 0 ∧
        ∃ k v, TurnAt (border model k) (par 1) (path t) v) := by
  classical
  obtain ⟨z0,⟨hz0,_,mem0,_,turn0,_⟩,_⟩ := isolated0
  let t0 := base 1 z0 0
  have eq0 : base 1 z0 = path t0 := (graphExact _).mp (branch.2.1 _ mem0)
  rw [eq0] at mem0 turn0
  have root0 := critical t0 0 _ turn0
  obtain ⟨z1,⟨hz1,_,mem1,_,turn1,_⟩,_⟩ := isolated1
  let t1 := base 1 z1 0
  have eq1 : base 1 z1 = path t1 := (graphExact _).mp (branch.2.1 _ mem1)
  rw [eq1] at mem1 turn1
  have root1 := critical t1 0 _ turn1
  have ne0_1 : t0 ≠ t1 := by
    intro e
    exact separate0_1 _ _ hz0 hz1 (eq0.trans ((congrArg path e).trans eq1.symm))
  obtain ⟨z2,⟨hz2,_,mem2,_,turn2,_⟩,_⟩ := isolated2
  let t2 := base 1 z2 0
  have eq2 : base 1 z2 = path t2 := (graphExact _).mp (branch.2.1 _ mem2)
  rw [eq2] at mem2 turn2
  have root2 := critical t2 0 _ turn2
  have ne0_2 : t0 ≠ t2 := by
    intro e
    exact separate0_2 _ _ hz0 hz2 (eq0.trans ((congrArg path e).trans eq2.symm))
  have ne1_2 : t1 ≠ t2 := by
    intro e
    exact separate1_2 _ _ hz1 hz2 (eq1.trans ((congrArg path e).trans eq2.symm))
  let S : Finset ℝ := {t0, t1, t2}
  have card : S.card = 3 := by
    have no0 : t0 ∉ ({t1, t2} : Finset ℝ) := by simp [ne0_1, ne0_2]
    have no1 : t1 ∉ ({t2} : Finset ℝ) := by simp [ne1_2]
    unfold S
    rw [Finset.card_insert_of_notMem no0]
    rw [Finset.card_insert_of_notMem no1]
    simp
  have back : ∀ t ∈ S, deriv curve t = 0 ∧ path t ∈ region model pieces ∧
      deriv (deriv curve) t ≠ 0 ∧ ∃ k v, TurnAt (border model k) (par 1) (path t) v := by
    intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨root0,mem0,simple _ root0,0,_,turn0⟩
    · exact ⟨root1,mem1,simple _ root1,0,_,turn1⟩
    · exact ⟨root2,mem2,simple _ root2,0,_,turn2⟩
  refine ⟨S,card,?_,fun t ht => (back t ht).2⟩
  let q : Polynomial ℝ := Polynomial.C ((4 : ℝ) / 1) * Polynomial.X^3 + Polynomial.C ((-1 : ℝ) / 2500) * Polynomial.X^1 + Polynomial.C ((1 : ℝ) / 10000000) * Polynomial.X^0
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
end LeanCAP.Run.R39073db50530be26852fb0324f7c79124a234062402b6e4db1d8bae5405f1e24
