"""Fixed-level classification on compact piecewise rational graphs.
Sturm predicts distinct counts. Lean checks separate algebraic witnesses.
"""

import sympy as sp
from classify import rational

X = sp.Symbol("x")

def read(s):
    return sp.Rational(-rational(s[1:]) if type(s) is str and s.startswith("-") else rational(s))

def poly(a):
    if not isinstance(a,list) or not 1 <= len(a) <= 7:
        raise ValueError("expected 1 to 7 coefficients, ascending")
    return sp.Poly.from_list(list(reversed(list(map(read,a)))), X, domain=sp.QQ)

def num(x):
    return f"({x})"

def expr(f, x="x"):
    return "("+" + ".join(f"({v})*{x}^{i}" for (i,),v in f.terms())+")"

def sign(v):
    return int(sp.sign(v))

def changes(seq,x):
    s = [sign(f.eval(x)) for f in seq if f.eval(x)]
    return sum(i!=j for i,j in zip(s,s[1:]))

def positive(g,a,b,delta=False):
    # Homogeneous coordinates on a segment or the triangle a < x < y < b.
    # For the triangle expand (g(y)-g(x))/(y-x) in nonnegative gaps.
    U,V,W = sp.symbols("U V W")
    gaps = [U,V,W] if delta else [U,V]
    names = [f"(x-{num(a)})","(y-x)",f"({num(b)}-y)"] if delta else [f"(x-{num(a)})",f"({num(b)}-x)"]
    S = sum(gaps)/(b-a)
    left = a*S+U
    right = left+V
    d = g.degree()
    result = 0
    for (k,),coef in g.terms():
        power = (sum(left**i*right**(k-1-i) for i in range(k)) if delta else left**k)
        result += coef*power*S**(d-k)
    terms = sp.Poly(result,*gaps).terms()
    if any(c<=0 for _,c in terms):
        return None
    return "("+" + ".join(num(c)+"".join(f"*{n}^{i}" for n,i in zip(names,key) if i)
                           for key,c in terms)+")"

def solve(d, constraints=()):
    if set(d)!={"schema","cuts","pieces","level"} or not isinstance(d["cuts"],list):
        raise ValueError("expected cuts, pieces, level")
    cuts = list(map(read,d["cuts"]))
    ps = d["pieces"]
    if not isinstance(ps,list) or not 1<=len(ps)<=8 or len(cuts)!=len(ps)+1 or cuts!=sorted(set(cuts)):
        raise ValueError("need strictly increasing cuts, one more than pieces")
    level = read(d["level"])
    parts, tests = [], []
    for i,p in enumerate(ps):
        if type(p)!=dict or set(p)!={"num","den"}:
            raise ValueError("need num and den")
        n,z = poly(p["num"]),poly(p["den"])
        f = n-level*z
        if z.is_zero or f.is_zero:
            raise ValueError("identically zero denominator or residual")
        sq = f.sqf_part()
        g = sq.exquo(sq.gcd(z))
        m = max(1,f.degree())
        v = f.exquo(g)
        k = ((g*z)**m).exquo(f)
        s,t,unit = g.gcdex(z)
        if unit.as_expr()!=1 or k.degree()>36:
            raise ValueError("unsupported reduction")
        parts.append((g,g.sturm()))
        tests.append(f"({expr(z)} ≠ 0 ∧ {expr(n)} / {expr(z)} = {num(level)})")
        if i==0:
            lines = ["import LeanCAP.Classification","open LeanCAP.Classification Set",
                     "namespace GlobalCheck","set_option maxHeartbeats 4000000"]
        lines += [f"theorem eq{i} (x : ℝ) : {tests[-1]} ↔ {expr(g)} = 0 := by",
                  f"  exact reduceRational (v := {expr(v)}) (k := {expr(k)}) (m := {m})",
                  f"    (s := {expr(s)}) (t := {expr(t)}) (by ring) (by ring) (by ring)"]
    body = tests[-1]
    for i in reversed(range(len(ps)-1)):
        body = f"if x < {num(cuts[i+1])} then {tests[i]} else ({body})"
    if constraints:
        lines.append(f"def scalarRoot (x : ℝ) : Prop := {body}")
        body="("+body+") ∧ "+" ∧ ".join(f"0 ≤ {expr(q)}" for q in constraints)
    lines.append(f"def holds (x : ℝ) : Prop := {body}")
    roots = []
    def point(a,i):
        val = int(parts[i][0].eval(a)==0 and all(q.eval(a)>=0 for q in constraints))
        if val:
            roots.append([str(a),str(a)])
        return val
    def node(i,a,b,depth):
        nonlocal lines
        if depth>40 or len(lines)>4000:
            raise ValueError("subdivision limit reached")
        g,seq = parts[i]
        count = changes(seq,a)-changes(seq,b)-int(g.eval(b)==0)
        signb = sign(g.eval(b))
        proof = None
        if count==0:
            h = sign(g.eval((a+b)/2))*g
            proof = positive(h,a,b)
        elif count==1 and sign(g.eval(a))*signb==-1:
            h = signb*g
            proof = positive(h,a,b,True)
        signs=[]
        excluded=None
        if constraints and count:
            for index,q in enumerate(constraints):
                if q.is_zero:
                    signs.append(None)
                    continue
                pos=positive(q,a,b)
                if not pos:
                    neg=positive(-q,a,b)
                    if neg:
                        excluded=(index,neg)
                        break
                signs.append(pos)
            if excluded:
                count=0
                proof=True
            elif any(not pos and not q.is_zero for pos,q in zip(signs,constraints)):
                proof=None
        name = "cell"+str(len(lines))
        if proof:
            lines.append(f"theorem {name} : (cell holds {num(a)} {num(b)}).encard = {count} := by")
            conds = []
            for j,c in enumerate(cuts[1:],1):
                if j==len(ps) or j>i+1:
                    break
                conds.append(f"if_neg (show ¬ x < {num(c)} by linarith)" if j<=i else
                             f"if_pos (show x < {num(c)} by linarith)")
            def reduce(indent):
                lines.append(indent+"unfold holds")
                lines.append(indent+"rw ["+", ".join(conds+[f"eq{i}"])+"]")
            if excluded:
                j,neg=excluded
                lines += ["  apply emptyCell","  intro x l u","  unfold holds",
                          "  rintro ⟨_,a1,a2,a3,a4⟩","  have l' := sub_pos.mpr l",
                          "  have u' := sub_pos.mpr u",
                          f"  have hp : 0 < ({neg} : ℝ) := by positivity",
                          f"  have hn : ({neg} : ℝ) = -{expr(constraints[j])} := by ring",
                          f"  linarith only [hp,hn,a{j+1}]"]
            elif not count:
                lines += ["  apply emptyCell","  intro x l u"]
                reduce("  ")
                lines += ["  rintro ⟨e,_⟩" if constraints else "  intro e",f"  have w : 0 < ({proof} : ℝ) := by",
                          "    have l' := sub_pos.mpr l","    have u' := sub_pos.mpr u",
                          "    positivity",f"  have k : ({proof} : ℝ) = {expr(h)} := by ring","  linarith"]
            else:
                roots.append([str(a),str(b)])
                lines += [f"  apply oneCell (a := {num(a)}) (b := {num(b)}) holds (fun x => {expr(h)}) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)",
                          "  · intro x l u"]
                reduce("    ")
                if constraints:
                    lines += ["    have l' := sub_pos.mpr l","    have u' := sub_pos.mpr u"]
                    for j,(q,pos) in enumerate(zip(constraints,signs)):
                        lines.append(f"    have a{j+1} : 0 ≤ {expr(q)} := by")
                        if pos:
                            lines += [f"      rw [show {expr(q)} = ({pos} : ℝ) by ring]", "      positivity"]
                        else:
                            lines.append("      norm_num")
                    lines.append("    rw [and_iff_left (by exact ⟨a1,a2,a3,a4⟩)]")
                lines += ["    all_goals constructor <;> intro e <;> linarith",
                          "  · intro x y l t u","    have l' := sub_pos.mpr l",
                          "    have u' := sub_pos.mpr u","    have t' := sub_pos.mpr t",
                          f"    have e : {expr(h,'y')} - {expr(h)} = (y-x)*{proof} := by ring",
                          "    rw [e]","    positivity"]
            return name,count
        mid = (a+b)/2
        if constraints and count:
            mid=next((t for t in sorted(g.ground_roots()) if a<t<b),mid)
        return join(a,mid,b,node(i,a,mid,depth+1),point(mid,i),node(i,mid,b,depth+1))
    def join(a,m,b,left,at,right):
        name = "cell"+str(len(lines))
        cnt = left[1]+at+right[1]
        lines.extend([f"theorem {name} : (cell holds {num(a)} {num(b)}).encard = {cnt} := by",
            "  classical",f"  rw [splitCell (a := {num(a)}) (b := {num(b)}) holds (m := {num(m)}) (by norm_num) (by norm_num), {left[0]}, {right[0]}, atPoint]",
            "  norm_num [holds]"])
        return name,cnt
    total = point(cuts[0],0)
    tree = node(0,cuts[0],cuts[1],0)
    for i in range(1,len(ps)):
        tree = join(cuts[0],cuts[i],cuts[i+1],tree,point(cuts[i],i),node(i,cuts[i],cuts[i+1],0))
    total += tree[1]+point(cuts[-1],len(ps)-1)
    lines += [f"theorem result : {{x : ℝ | {num(cuts[0])} ≤ x ∧ x ≤ {num(cuts[-1])} ∧ holds x}}.encard = {total} := by",
              "  classical",f"  rw [closedCount (a := {num(cuts[0])}) (b := {num(cuts[-1])}) holds (by norm_num), {tree[0]}, atPoint, atPoint]",
              "  norm_num [holds]","#print axioms result","end GlobalCheck"]
    return "\n".join(lines)+"\n",dict(count=total,search_intervals=roots,level=str(level))
