"""Exact contracting cycles of a scalar polynomial, with minimal period."""

from fractions import Fraction as Q
from nonlinear190 import q, lit, require, expr, plus, positive, signs, enclosure, value
from polynomial1100 import derivative, s, start, finish


def itinerary(p, x, n):
    # Warm up numerically. Only rational interval inclusions enter the proof.
    from math import isfinite

    c = [float(p.get((i,), 0)) for i in range(1 + max(t[0] for t in p))]

    def step(t):
        u = 0
        for a in reversed(c):
            u = u * t + a
        require(isfinite(u) and abs(u) < 1e6, "escaping orbit")
        return u

    x = float(x)
    for i in range(1024):
        x = step(x)
    for k in range(4, 10):
        scale = 10**10
        box = (
            Q(round(x * scale), scale) - Q(1, 10**k),
            Q(round(x * scale), scale) + Q(1, 10**k),
        )
        seq = [box]
        for j in range(n - 1):
            a, b = enclosure(p, [seq[-1]])
            if max(abs(a), abs(b)) > 100000:
                break
            seq.append((Q(a * scale // 1 - 1, scale), Q(-(-b * scale // 1) + 1, scale)))
        if len(seq) == n:
            a, b = enclosure(p, [seq[-1]])
            if box[0] < a <= b < box[1]:
                return seq
    raise ValueError("could not isolate requested itinerary")


def cycle(d):
    require(
        set(d) == {"schema", "coefficients", "period", "seed"}
        and 2 <= len(d["coefficients"]) <= 6
        and type(d["period"]) is int
        and 1 <= d["period"] <= 16,
        "map input, degree or period",
    )
    p = {(i,): q(v) for i, v in enumerate(d["coefficients"]) if q(v)}
    dp = {(i - 1,): i * c for (i,), c in p.items() if i}
    require(bool(dp), "nonconstant map required")
    n = d["period"]
    boxes = itinerary(p, q(d["seed"]), n)
    l, u = boxes[0]
    require(
        all(b < l or u < a for a, b in boxes[1:]), "lower period cannot be excluded"
    )
    x = s.Symbol("x")
    der = derivative(
        sum(s.Rational(c) * x**i for (i,), c in p.items()),
        [x],
        [],
        ["(hasDerivAt_id' x0)"],
        "x0",
    )
    L = start() + [
        f"def f (x0 : ℝ) := {expr(p)}",
        f"def df (x0 : ℝ) := {expr(dp)}",
        "theorem diff (x0 : ℝ) : HasDerivAt f (df x0) x0 := by",
        f"  convert {der} using 1 <;> (try funext w) <;> simp [f,df] <;> ring",
    ]
    dom = lambda j: "Set.Icc " + " ".join(map(lit, boxes[j % n]))
    bound = Q(1)
    L += ["def g0 (x : ℝ) := x", "def d0 (_ : ℝ) : ℝ := 1"]
    for i, box in enumerate(boxes):
        j = i + 1
        a, b = boxes[j % n]
        m = max(map(abs, enclosure(dp, [box])))
        bound *= m
        L += [
            f"def g{j} (x : ℝ) := f (g{i} x)",
            f"def d{j} (x : ℝ) := df (g{i} x)*d{i} x",
            f"theorem deriv{j} (x : ℝ) : HasDerivAt g{j} (d{j} x) x := by",
            f"  exact (diff (g{i} x)).comp x "
            + (f"(deriv{i} x)" if i else "(hasDerivAt_id' x)"),
            f"theorem iter{j} (x : ℝ) : f^[{j}] x = g{j} x := by",
            "  rw [show "
            + str(j)
            + " = "
            + str(i)
            + "+1 by rfl,Function.iterate_succ_apply'"
            + (f",iter{i}" if i else "")
            + "] <;> rfl",
            f"theorem step{j} (x0 : ℝ) (h : x0 ∈ {dom(i)}) : f x0 ∈ {dom(j)} ∧ |df x0| ≤ {lit(m)} := by",
            "  have hl := h.1; have hu := h.2",
            *["  " + r for r in signs([box])],
        ]
        for k, pol in enumerate(
            [
                plus(p, {(0,): a}, -1),
                plus({(0,): b}, p, -1),
                plus({(0,): m}, dp),
                plus({(0,): m}, dp, -1),
            ]
        ):
            L += [f"  have p{k} : 0 ≤ {expr(pol)} := by", "    " + positive(pol, [box])]
        L += [
            "  unfold f df; rw [Set.mem_Icc,abs_le]; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith",
            f"theorem chain{j} (x : ℝ) (hx : x ∈ {dom(0)}) : g{j} x ∈ {dom(j)} ∧ |d{j} x| ≤ {lit(bound)} := by",
        ]
        if i:
            L += [
                f"  obtain ⟨hh,hb⟩ := chain{i} x hx",
                f"  obtain ⟨h1,h2⟩ := step{j} _ hh",
                f"  refine ⟨h1,?_⟩; unfold d{j}; rw [abs_mul]",
                "  exact (mul_le_mul h2 hb (abs_nonneg _) (by norm_num)).trans (by norm_num)",
            ]
        else:
            L += ["  simpa [g1,g0,d1,d0] using step1 x hx"]
    require(bound < 1, "return derivative does not contract")
    L += [
        f"theorem result : ∃ x ∈ {dom(0)}, f^[{n}] x = x ∧",
        f"    (∀ k : ℕ, 0 < k → k < {n} → f^[k] x ≠ x) ∧",
        f"    HasDerivAt f^[{n}] (d{n} x) x ∧ |d{n} x| < 1 ∧",
        f"    ∀ y ∈ {dom(0)}, f^[{n}] y=y → y=x := by",
        f"  let R := fun x => x-g{n} x",
        f"  have D (x : ℝ) : HasDerivAt R (1-d{n} x) x := (hasDerivAt_id' x).sub (deriv{n} x)",
        f"  have C : ContinuousOn R ({dom(0)}) := fun x _ => (D x).continuousAt.continuousWithinAt",
        f"  have M : StrictMonoOn R ({dom(0)}) := by",
        f"    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 1-d{n} x) (convex_Icc _ _) C",
        "    · exact fun x _ => (D x).hasDerivWithinAt",
        f"    · intro x hx; have h := (chain{n} x (interior_subset hx)).2",
        "      linarith [(abs_le.mp h).2]",
        f"  have lo := (chain{n} {lit(l)} (by norm_num)).1.1",
        f"  have hi := (chain{n} {lit(u)} (by norm_num)).1.2",
        f"  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show {lit(l)} ≤ {lit(u)} by norm_num) C",
        f"    (show (0:ℝ) ∈ Set.Icc (R {lit(l)}) (R {lit(u)}) from ⟨sub_nonpos.mpr lo,sub_nonneg.mpr hi⟩)",
        f"  refine ⟨x,hx,by rw [iter{n}]; exact (sub_eq_zero.mp e).symm,?_,?_,?_,?_⟩",
        "  · intro k hk hn; interval_cases k",
    ]
    for i in range(1, n):
        L += [
            f"    · rw [iter{i}]; have h := (chain{i} x hx).1; intro eq; linarith [h.1,h.2,hx.1,hx.2]"
        ]
    L += [
        f"  · rw [show f^[{n}] = g{n} from funext iter{n}]; exact deriv{n} x",
        f"  · exact lt_of_le_of_lt (chain{n} x hx).2 (by norm_num)",
        f"  · intro y hy h; rw [iter{n}] at h; exact M.injOn hy hx ((sub_eq_zero.mpr h.symm).trans e.symm)",
    ]
    return finish(
        L,
        dict(
            period=n,
            boxes=[[str(a), str(b)] for a, b in boxes],
            multiplier_bound=str(bound),
            scope="minimal period and uniqueness within the starting interval",
        ),
    )
