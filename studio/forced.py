"""Taylor predictors with two strict Bernstein fences for a unit-time return."""

from fractions import Fraction as Q
from pathlib import Path

from nonlinear190 import q, lit, expr, positive, signs, enclosure, require
from polynomial1100 import derivative, s

UNIT = [(Q(0), Q(1))]


def predict(a, b, q0, x, order, delta):
    c = [x]
    for n in range(order):
        rhs = q0 if n == 1 else -q0 if n == 2 else 0
        c.append(
            (rhs - a * c[n] - b * sum(c[j] * c[n - j] for j in range(n + 1))) / (n + 1)
        )
    c[1] += delta
    return {(i,): v for i, v in enumerate(c) if v}


def residual(p, a, b, q0):
    # F(t,p(t)) - p'(t)
    d = {(1,): q0, (2,): -q0}
    for (i,), v in p.items():
        d[i,] = d.get((i,), 0) - a * v
        if i:
            d[i - 1,] = d.get((i - 1,), 0) - i * v
        for (j,), w in p.items():
            d[i + j,] = d.get((i + j,), 0) - b * v * w
    return {k: v for k, v in d.items() if v}


def forced(d):
    require(
        set(d)
        == {"schema", "linear", "quadratic", "forcing", "interval", "order", "margin"},
        "forced input keys",
    )
    a, b, q0, delta = [q(d[k]) for k in ("linear", "quadratic", "forcing", "margin")]
    l, u = map(q, d["interval"])
    n = d["order"]
    require(
        type(n) is int
        and 3 <= n <= 8
        and delta > 0
        and 0 < q0
        and 0 <= b
        and 2 * b < a
        and q0 + a + b <= Q(1, 2)
        and -Q(1, 2) <= l < u <= Q(1, 2),
        "Picard or damping conditions failed",
    )
    A, B, C, K = map(lit, (a, b, q0, a - 2 * b))
    F = f"(drive {A} {B} {C})"
    lines = [
        Path(__file__).with_name("Shoot.lean").read_text(),
        "namespace GlobalCheck",
        "open LeanDog Set Metric",
        "open scoped NNReal",
        "set_option maxHeartbeats 10000000",
        "set_option maxRecDepth 5000",
    ]
    report = {
        "scope": "unit-period forced scalar solution, unique and contracting in the proved tube",
        "initial": d["interval"],
        "squared_contraction": str(1 / (1 + a - 2 * b)),
    }
    t = s.Symbol("t")
    for name, v, side in [("lower", l, 1), ("upper", u, -1)]:
        p = predict(a, b, q0, v, n, -side * delta)
        dp = {(i - 1,): i * c for (i,), c in p.items() if i}
        gap = {k: side * w for k, w in residual(p, a, b, q0).items()}
        lo, hi = enclosure(p, UNIT)
        end = sum(p.values())
        require(
            enclosure(gap, UNIT)[0] > 0
            and side * (end - v) > 0
            and lo >= -1
            and hi <= 1,
            "inconclusive Taylor fence, adjust bracket, margin or order",
        )
        report[name] = dict(
            coefficients=[str(p.get((i,), 0)) for i in range(n + 1)],
            end=str(end),
            residual_margin=str(enclosure(gap, UNIT)[0]),
        )
        der = derivative(
            sum(s.Rational(c) * t**i for (i,), c in p.items()),
            [t],
            [],
            ["(hasDerivAt_id' x0)"],
            "x0",
        )
        cond = (
            f"d{name} x0 < {F} x0 ({name} x0)"
            if side == 1
            else f"{F} x0 ({name} x0) < d{name} x0"
        )
        lines += [
            f"def {name} (x0 : ℝ) := {expr(p)}",
            f"def d{name} (x0 : ℝ) := {expr(dp)}",
            f"theorem diff{name} (x0 : ℝ) : HasDerivAt {name} (d{name} x0) x0 := by",
            f"  convert {der} using 1 <;> (try funext w) <;> simp [{name},d{name}] <;> ring",
            f"theorem fence{name} (x0 : ℝ) (h : x0 ∈ Icc (0:ℝ) 1) : {cond} := by",
            "  have hl := h.1; have hu := h.2",
            *["  " + w for w in signs(UNIT)],
            f"  have pos : 0 < {expr(gap)} := by",
            "    " + positive(gap, UNIT, True),
            f"  unfold drive {name} d{name}; linarith only [pos]",
        ]
        if side == 1:
            g = p.copy()
            g[0,] = g.get((0,), 0) + 1
            lines += [
                "theorem bottom (x0 : ℝ) (h : x0 ∈ Icc (0:ℝ) 1) : -1 ≤ lower x0 := by",
                "  have hl := h.1; have hu := h.2",
                *["  " + w for w in signs(UNIT)],
                f"  have pos : 0 ≤ {expr(g)} := by",
                "    " + positive(g, UNIT),
                "  unfold lower; linarith only [pos]",
            ]
    lines.append(f"""
theorem pic : IsPicardLindelof {F} (⟨0,le_rfl,zero_le_one⟩ : Icc (0:ℝ) 1)
    0 1 (1/2) (1/2) 1 := by
  constructor
  · intro t _
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h : |x| ≤ 1 := by simpa [mem_closedBall,Real.dist_eq] using hx
    have g : |y| ≤ 1 := by simpa [mem_closedBall,Real.dist_eq] using hy
    have bound : |-{A}-{B}*(x+y)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp g).1,(abs_le.mp g).2]
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    rw [show {F} t x - {F} t y = (-{A}-{B}*(x+y))*(x-y) by unfold drive; ring,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) bound
  · intro x _; unfold drive; fun_prop
  · intro t ht x hx
    have h : |x| ≤ 1 := by simpa [mem_closedBall,Real.dist_eq] using hx
    have z : x^2 ≤ 1 := by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
    have w : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have p : t*(1-t) ≤ 1 := by nlinarith [sq_nonneg (t-1/2)]
    rw [Real.norm_eq_abs,abs_le]
    unfold drive
    norm_num
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,sq_nonneg x]
  · norm_num

theorem result :
    ∃ y : ℝ → ℝ, Function.Periodic y 1 ∧
      (∀ j : ℤ, Sol {F} (fun t => y (t+j))) ∧
      (∃ t ∈ Icc (0:ℝ) 1, y t ≠ y 0) ∧
      y 0 ∈ Ioo {lit(l)} {lit(u)} ∧
      (∀ t ∈ Icc (0:ℝ) 1, y t ∈ Icc (lower t) (upper t)) ∧
      ∀ z, Sol {F} z → (∀ t ∈ Icc (0:ℝ) 1, -1 ≤ z t) →
        (1+{K})*(y 1-z 1)^2 ≤ (y 0-z 0)^2 ∧ (z 1=z 0 → z 0=y 0) := by
  obtain ⟨v,dv,ev,hv,box⟩ := closedShot {F} lower upper dlower dupper pic
    (by norm_num [lower,upper]) (by
      intro x hx; norm_num [lower,upper] at hx
      simp [mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith [hx.1,hx.2])
    difflower diffupper fencelower fenceupper (by norm_num [lower]) (by norm_num [upper])
  let y := fun t : ℝ => v (Int.fract t)
  have same (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y t = v t := by
    unfold y
    rcases ht.2.eq_or_lt with e|e
    · rw [e,Int.fract_one,ev]
    · rw [Int.fract_eq_self.mpr ⟨ht.1,e⟩]
  have dy : Sol {F} y := by
    intro t ht
    rw [same t ht]
    exact (dv t ht).congr same (same t ht)
  have per : Function.Periodic y 1 := by intro t; simp [y,Int.fract_add_one]
  have zero : y 1 = y 0 := by simpa using per 0
  have low (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : -1 ≤ y t := by
    rw [same t ht]; exact (bottom t ht).trans (box t ht).1
  refine ⟨y,per,?_,?_,?_,?_,?_⟩
  · intro j
    simpa only [y,Int.fract_add_intCast] using dy
  · by_contra! h
    have van (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : {F} t (y 0) = 0 := by
      have mem := Ioo_subset_Icc_self ht
      have der := (dy t mem).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rw [h t mem] at der
      exact der.unique ((hasDerivAt_const t (y 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun x hx => h x hx)))
    have h1 := van (1/4) (by norm_num)
    have h2 := van (1/2) (by norm_num)
    unfold drive at h1 h2; linarith
  · rw [same 0 (by norm_num)]; norm_num [lower,upper] at hv; exact hv
  · intro t ht; rw [same t ht]; exact box t ht
  · intro z dz bz
    have r := dissipate (k:={K}) (by norm_num) (by norm_num) (by norm_num) dy dz low bz 1 (by norm_num)
    rw [mul_one] at r
    refine ⟨r,?_⟩
    intro close
    rw [zero,close] at r
    nlinarith [sq_nonneg (y 0-z 0)]
end GlobalCheck
""")
    return "\n".join(lines), report
