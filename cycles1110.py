"""Validated scalar return maps and rotational cycles with transverse modes."""
from newton190 import newton
from nonlinear190 import require,q,lit,positive,signs,expr,plus,enclosure,Q


def periodic(d):
    orbit=d['schema']=='leancap.amplitude/1'
    keys={'schema','coefficients','interval','rounds'}
    if orbit: keys.update(['frequency','decay'])
    require(set(d)==keys,'unexpected fields')
    raw={key:d[key] for key in ('coefficients','interval','rounds')}
    raw['schema']='leancap.newton/1'
    src,r=newton(raw)
    a,b=map(q,d['interval'])
    box=[(a,b)]
    g={(i-1,):i*q(c) for i,c in enumerate(d['coefficients']) if i and q(c)}
    low,high=enclosure(g,box)
    require(low>0,'positive derivative required for residual')
    l,h=map(Q,r['interval'])
    dom=f'Set.Icc {lit(a)} {lit(b)}'
    small=f'Set.Icc {lit(l)} {lit(h)}'
    L=[src.split('#print axioms')[0],'open LeanCAP.Dynamics',
       f'theorem pos (x0 : ℝ) (hx : x0 ∈ {dom}) : 0 < df x0 := by',
       '  have hl := hx.1; have hu := hx.2','  unfold df',*['  '+w for w in signs(box)],'  '+positive(g,box,True)]
    if not orbit:
        require(high<2,'no certified absolute contraction')
        upper=plus({(0,):Q(2)},g,-1)
        L += ['def P (x : ℝ) := x-f x',
              f'theorem bound (x0 : ℝ) (hx : x0 ∈ {dom}) : |1-df x0| < 1 := by',
              '  have hl := hx.1; have hu := hx.2',*['  '+w for w in signs(box)],
              f'  have t : 0 < {expr(upper)} := by','    '+positive(upper,box,True),
              '  have u := pos x0 hx; unfold df at *; rw [abs_lt]; constructor <;> linarith',
              f'theorem shoot : ∃ s ∈ {small}, P s=s ∧ HasDerivAt P (1-df s) s ∧ |1-df s| < 1 ∧',
              f'    ∀ z ∈ {dom}, P z=z → z=s := by',
              '  obtain ⟨s,hs,e,unique⟩ := result',
              f'  have large : s ∈ {dom} := ⟨by linarith [hs.1], by linarith [hs.2]⟩',
              "  refine ⟨s,hs,by simp [P,e],(hasDerivAt_id' s).sub (d s),bound s large,?_⟩",
              '  intro z hz h; apply unique z hz; unfold P at h; linarith']
        r.update(return_derivative=[str(1-high),str(1-low)],scope='P(s)=s-f(s), supplied polynomial residual only')
    else:
        w=q(d['frequency'])
        require(a>=0 and l>0 and w>0,'positive squared radius and frequency required')
        require(type(d['decay']) is list and len(d['decay'])<=12,'up to 12 additional modes')
        rates=list(map(q,d['decay']))
        require(all(v>0 for v in rates),'strictly positive transverse decay required')
        L+= [f'def omega := {lit(w)}',
             'def A (x y : ℝ) := -f (x^2+y^2)*x-omega*y',
             'def B (x y : ℝ) := omega*x-f (x^2+y^2)*y',
             'theorem radial (x y : ℝ) : 2*x*A x y+2*y*B x y = -2*(x^2+y^2)*f (x^2+y^2) := by unfold A B; ring',
             f'theorem stable (s : ℝ) (hs : s ∈ {dom}) (zero : f s=0)',
             '    (X Y : ℝ → ℝ) (I : Set ℝ) (conv : Convex ℝ I)',
             f'    (valid : ∀ t ∈ I, X t^2+Y t^2 ∈ {dom})',
             '    (dx : ∀ t ∈ I, HasDerivAt X (A (X t) (Y t)) t)',
             '    (dy : ∀ t ∈ I, HasDerivAt Y (B (X t) (Y t)) t) :',
             '    AntitoneOn (fun t => (X t^2+Y t^2-s)^2) I := by',
             '  apply radialStability f _ _ s zero hs increasing (fun t => X t^2+Y t^2) I conv valid (by intros; positivity)',
             '  intro t ht; rw [← radial]',
             '  convert ((dx t ht).pow 2).add ((dy t ht).pow 2) using 1 <;> simp <;> ring',
             f'theorem cycleResult : ∃ s ∈ {small}, f s=0 ∧ ∃ T : ℝ, 0<T ∧ T*omega=2*Real.pi ∧',
             '    (∃ X Y : ℝ → ℝ, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧',
             '      ∀ t, X t^2+Y t^2=s ∧ HasDerivAt X (A (X t) (Y t)) t ∧ HasDerivAt Y (B (X t) (Y t)) t) ∧',
             '    HasDerivAt (fun x => -2*x*f x) (-2*s*df s) s ∧',
             '    ∃ V : ℝ → ℝ, V 0=1 ∧ (∀ t, HasDerivAt V (-2*s*df s*V t) t) ∧',
             '      V T = Real.exp (-2*s*df s*T) ∧ 0 < V T ∧ V T < 1 := by',
             '  obtain ⟨s,hs,e,_⟩ := result',
             f'  have big : s ∈ {dom} := ⟨by linarith [hs.1], by linarith [hs.2]⟩',
             '  have h : 0<s := by linarith [hs.1]',
             '  obtain ⟨T,ht,hw,X,Y,hx,px,py,D⟩ := cycle s 1 h one_pos (fun _ => 1) (fun _ => omega) (by norm_num [omega])',
             '  refine ⟨s,hs,e,T,ht,hw,⟨X,Y,hx,px,py,?_⟩,multiplier f s (df s) T e (d s) h (pos s big) ht⟩',
             '  intro t; obtain ⟨r,u,v⟩ := D t; rw [div_one] at r',
             '  exact ⟨r,by simpa [fx,A,r,e] using u,by simpa [fy,B,r,e] using v⟩']
        for i,v in enumerate(rates):
            L += [f'theorem mode{i} (T : ℝ) (ht : 0<T) :',
                  f'    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0:ℝ)) (-{lit(v)}*0) t) ∧',
                  f'    ∃ Z : ℝ → ℝ, Z 0=1 ∧ (∀ t, HasDerivAt Z (-{lit(v)}*Z t) t) ∧ 0 < Z T ∧ Z T < 1 := by',
                  f'  refine ⟨fun t => by simpa using hasDerivAt_const t (0:ℝ),fun t => Real.exp (-{lit(v)}*t),by simp,?_,Real.exp_pos _,?_⟩',
                  f"  · intro t; convert ((hasDerivAt_id' t).const_mul (-{lit(v)})).exp using 1 <;> simp [mul_comm]",
                  f'  · apply Real.exp_lt_one_iff.mpr; exact mul_neg_of_neg_of_pos (by norm_num) ht']
        r.update(dimension=2+len(rates),period_pi=str(2/w),scope='squared radius with uncoupled stable modes')
    return '\n'.join(L+['end','end GlobalCheck','']),r
