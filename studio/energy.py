"""Discover diagonal quadratic Lyapunov functions by exact cancellation."""

from polynomial1100 import s, start, finish, show, read, require, lit, derivative


def energy(d):
    n = len(d["field"])
    require(set(d) == {"schema", "field"} and 1 <= n <= 8, "one to eight components")
    x = s.symbols("x:" + str(n))
    w = s.symbols("w:" + str(n))
    f = [read(row, x) for row in d["field"]]
    L = s.Poly(-sum(2 * a * u * v for a, u, v in zip(w, x, f)), *x)
    eq = [c for m, c in L.terms() if any(j % 2 for j in m)]
    if eq:
        answer = s.linsolve(eq, w)
        require(bool(answer), "no cancelling weights")
        wt = [v.subs(dict.fromkeys(w, 1)) for v in next(iter(answer))]
    else:
        wt = [s.Integer(1)] * n
    require(min(wt) > 0, "no positive diagonal weights found")
    decay = s.Poly(L.as_expr().subs(dict(zip(w, wt))), *x)
    require(
        all(c >= 0 and all(j % 2 == 0 for j in m) for m, c in decay.terms()),
        "indefinite residual",
    )
    rate = min(decay.coeff_monomial(u**2) / v for u, v in zip(x, wt))
    require(rate > 0, "no strictly positive decay rate")
    V = sum(a * u**2 for a, u in zip(wt, x))
    D = -decay.as_expr()
    R = s.expand(-D - rate * V)
    args = " ".join(map(str, x))
    names = " ".join(f"Y{i}" for i in range(n))
    at = " ".join(f"(Y{i} t)" for i in range(n))
    der = derivative(V, x, [], [f"(d{i} t)" for i in range(n)], "t")
    bound = show(R, x) if R != 0 else "(0:ℝ)"
    lines = (
        ["import Mathlib.Analysis.SpecialFunctions.ExpDeriv"]
        + start()
        + [f"def F{i} ({args} : ℝ) := {show(g, x)}" for i, g in enumerate(f)]
    )
    lines += [
        f"def V ({args} : ℝ) := {show(V, x)}",
        f"def D ({args} : ℝ) := {show(D, x)}",
        f"theorem decay ({args} : ℝ) : D {args} ≤ -{lit(rate)} * V {args} := by",
        f"  have h : 0 ≤ {bound} := by " + ("norm_num" if R == 0 else "positivity"),
        "  unfold D V; linarith only [h]",
        f"theorem result ({names} : ℝ → ℝ)",
    ]
    lines += [f"    (d{i} : ∀ t, HasDerivAt Y{i} (F{i} {at}) t)" for i in range(n)]
    lines += [
        f"    : Antitone (fun t => Real.exp ({lit(rate)}*t)*V {at}) := by",
        f"  have dv (t : ℝ) : HasDerivAt (fun t => V {at}) (D {at}) t := by",
        f"    convert {der} using 1 <;> (try funext w) <;> simp [V,D,"
        + ",".join(f"F{i}" for i in range(n))
        + "] <;> ring",
        f"  let W := fun t => Real.exp ({lit(rate)}*t)*V {at}",
        f"  let G := fun t => Real.exp ({lit(rate)}*t)*({lit(rate)}*V {at}+D {at})",
        "  have dw (t : ℝ) : HasDerivAt W (G t) t := by",
        "    unfold W G",
        f"    convert (((hasDerivAt_id' t).const_mul {lit(rate)}).exp.mul (dv t)) using 1 <;> (try funext w) <;> simp <;> ring",
        "  have h : AntitoneOn W Set.univ := by",
        "    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_univ) (f' := G)",
        "    · exact fun t _ => (dw t).continuousAt.continuousWithinAt",
        "    · exact fun t _ => (dw t).hasDerivWithinAt",
        "    · intro t _; unfold G",
        f"      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le; linarith [decay {at}]",
        "  exact fun _ _ hxy => h (Set.mem_univ _) (Set.mem_univ _) hxy",
    ]
    return finish(
        lines,
        dict(
            scope="exponential decay along all globally defined solutions",
            weights=list(map(str, wt)),
            rate=str(rate),
        ),
    )
