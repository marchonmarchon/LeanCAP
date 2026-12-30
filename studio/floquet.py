"""Search real rational Floquet modes by exact Fourier coefficient matching."""

import sympy as s
from polynomial1100 import read, orbit, show, derivative, finish
from nonlinear190 import q, lit, require


def modes(d):
    require(
        set(d) == {"schema", "field", "curve", "frequency", "degree"}, "Floquet fields"
    )
    n = len(d["field"])
    k = d["degree"]
    require(
        2 <= n <= 4 and type(k) is int and 1 <= k <= 4,
        "two to four states and degree one to four",
    )
    w = s.Rational(q(d["frequency"]))
    require(w > 0 and len(d["curve"]) == n, "frequency and curve")
    x = s.symbols("x:" + str(n))
    u, v = s.symbols("u v")
    F = s.Matrix([read(row, x) for row in d["field"]])
    C = [read(row, (u, v)) for row in d["curve"]]
    A = F.jacobian(x).xreplace(dict(zip(x, C)))
    basis = [u**i for i in range(k + 1)] + [v * u**i for i in range(k)]
    m = len(basis)
    a = s.symbols("a:" + str(n * m))
    P = s.Matrix(n, m, a) * s.Matrix(basis)
    B = A * P - w * (u * P.diff(v) - v * P.diff(u))
    # Solve the projected eigenproblem, then enforce the entire tail identically.
    eq = []
    tail = []
    for f in B:
        rem = s.Poly(s.rem(f, v * v + u * u - 1, v), u, v)
        eq.extend(rem.coeff_monomial(b) for b in basis)
        tail.extend(t for ij, t in rem.terms() if sum(ij) > k)
    M = s.Matrix(eq).jacobian(a)
    extra = s.Matrix(tail).jacobian(a) if tail else s.zeros(0, n * m)
    found = []
    initial = s.zeros(n, 0)
    for lam in sorted(M.charpoly().as_poly().ground_roots()):
        for vec in (M - lam * s.eye(n * m)).col_join(extra).nullspace():
            p = P.xreplace(dict(zip(a, vec)))
            now = initial.row_join(p.subs({u: 1, v: 0}))
            if now.rank() > initial.cols:
                initial = now
                found.append((lam, p))
    require(initial.cols == n, "no complete real rational Floquet frame at this degree")
    return x, F, C, (u, v), w, found, initial


def floquet(d):
    x, F, C, uv, w, found, M = modes(d)
    n = len(x)
    u, v = uv
    base, _ = orbit({key: val for key, val in d.items() if key != "degree"})
    L = [
        "import Mathlib.Analysis.SpecialFunctions.ExpDeriv",
        base.split("#print axioms")[0],
    ]
    W = lit(w)
    L += [
        "set_option maxHeartbeats 18000000",
        f"def T := 2*π/{W}",
        f"def U (t : ℝ) := cos (t*{W})",
        f"def V (t : ℝ) := sin (t*{W})",
        "theorem phase (t : ℝ) : U (t+T)=U t ∧ V (t+T)=V t := by",
        f"  have ht : T*{W}=2*π := div_mul_cancel₀ _ (by norm_num)",
        "  unfold U V; rw [add_mul,ht,cos_add_two_pi,sin_add_two_pi]; exact ⟨rfl,rfl⟩",
    ]
    names = " ".join(f"x{i}" for i in range(n))
    allp = []
    for j, (lam, p) in enumerate(found):
        R = lit(lam)
        for i, g in enumerate(p):
            L += [
                f"def p{j}_{i} (u v : ℝ) := " + show(g, uv),
                f"def z{j}_{i} (t : ℝ) := exp ({R}*t)*p{j}_{i} (U t) (V t)",
                f"theorem factor{j}_{i} (t : ℝ) : z{j}_{i} (t+T)=exp ({R}*T)*z{j}_{i} t := by",
                f"  unfold z{j}_{i}; rw [(phase t).1,(phase t).2,mul_add,Real.exp_add]; ring",
            ]
        for i, g in enumerate(p):
            f = F[i]
            D = derivative(g, uv, [], ["du", "dv"], "t")
            tangent = w * (u * s.diff(g, v) - v * s.diff(g, u))
            J = sum(s.diff(f, xi).xreplace(dict(zip(x, C))) * a for xi, a in zip(x, p))
            h, rem = s.div(lam * g + tangent - J, u * u + v * v - 1, u, v)
            require(rem == 0, "nonzero mode residual")
            vals = ["(U t)", "(V t)"]
            expr = show(J, uv, vals)
            at = " ".join(f"(c{l} (U t) (V t)+r*z{j}_{l} t)" for l in range(n))
            derivs = [
                f"(((hasDerivAt_id' (0:ℝ)).mul_const (z{j}_{l} t)).const_add (c{l} (U t) (V t)))"
                for l in range(n)
            ]
            dirproof = derivative(f, x, [], derivs, "(0:ℝ)")
            L += [
                f"theorem variation{j}_{i} (t : ℝ) : ∃ d : ℝ, HasDerivAt z{j}_{i} d t ∧",
                f"    HasDerivAt (fun r => f{i} {at}) d 0 := by",
                f"  refine ⟨exp ({R}*t)*{expr},?_,?_⟩",
                f"  · have dt := (hasDerivAt_id' t).mul_const {W}",
                f"    have du : HasDerivAt U (-{W}*V t) t := by",
                f"      convert (Real.hasDerivAt_cos (t*{W})).comp t dt using 1 <;> simp [U,V,Function.comp_def] <;> ring",
                f"    have dv : HasDerivAt V ({W}*U t) t := by",
                f"      convert (Real.hasDerivAt_sin (t*{W})).comp t dt using 1 <;> simp [U,V,Function.comp_def] <;> ring",
                f"    have dp : HasDerivAt (fun r => p{j}_{i} (U r) (V r)) {show(tangent, uv, vals)} t := by",
                f"      unfold p{j}_{i}; convert {D} using 1 <;> (try funext r) <;> simp <;> ring",
                "    have e : U t^2+V t^2=1 := Real.cos_sq_add_sin_sq _",
                f"    have eq : exp ({R}*t)*{expr} = exp ({R}*t)*({R}*1)*p{j}_{i} (U t) (V t)+exp ({R}*t)*{show(tangent, uv, vals)} := by",
                f"      unfold p{j}_{i}; linear_combination -exp ({R}*t)*{show(h, uv, vals)} * e",
                f"    rw [eq]; unfold z{j}_{i}; convert (((hasDerivAt_id' t).const_mul {R}).exp.mul dp) using 1 <;> (try funext r) <;> simp <;> ring",
                f"  · unfold f{i}; convert {dirproof} using 1 <;> (try funext r) <;> simp ["
                + ",".join(
                    [f"c{l}" for l in range(n)]
                    + [f"z{j}_{l},p{j}_{l}" for l in range(n)]
                )
                + "] <;> ring",
            ]
        allp.extend([f"z{j}_{l},p{j}_{l}" for l in range(n)])
    comb = lambda i: "+".join(f"x{j}*z{j}_{i} 0" for j in range(n))
    L += [
        f"theorem independent ({names} : ℝ) "
        + " ".join(f"(h{i} : {comb(i)}=0)" for i in range(n))
        + " :",
        "    " + " ∧ ".join(f"x{i}=0" for i in range(n)) + " := by",
        "  norm_num [U,V," + ",".join(allp) + "] at *",
        "  constructor <;> first | linarith | (repeat' constructor) <;> linarith",
    ]
    return finish(
        L,
        dict(
            scope="Exact periodic orbit, independent real variational modes and period factors",
            period_pi=str(2 / w),
            exponents=[str(r) for r, _ in found],
            multiplier_exp_pi=[str(2 * r / w) for r, _ in found],
            basis=[list(map(str, p)) for _, p in found],
        ),
    )
