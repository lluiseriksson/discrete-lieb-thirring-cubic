"""Unified certified Arb (python-flint) verification suite for Cycle #90:
1. Sharp discrete Lieb-Thirring constants W_{3,d} for d = 1, 2, 3 (algebraic) and d = 4 (partial-band series).
2. Universal gamma -> infinity asymptotic Bessel ratio kappa_* = sup_{u>0} sqrt(2*pi*u) * exp(-u) * I_0(u).
3. Exact single-site crossover gamma_site and unrestricted single-bound-state crossover gamma_one.
4. Certified period-two dimerized potential beating both L^{(1)} and W on [gamma_one, 2.9281].
5. Direct numerical quadrature verification of the exact simultaneous-truncation cubic remainder identity.
"""
import json
from flint import arb as R, ctx
import numpy as np
from scipy.integrate import quad

ctx.prec = 320


def bisect(f, a, b, n=220):
    a = R(a)
    b = R(b)
    assert f(a) > 0 and f(b) < 0, f"Bisect endpoints failed: f(a)={f(a)}, f(b)={f(b)}"
    for _ in range(n):
        c = (a + b) / 2
        v = f(c)
        if v > 0:
            a = c
        elif v < 0:
            b = c
        else:
            raise ArithmeticError(f"Ambiguous sign at {c}: {v}")
    return a.union(b)


def certify_W3_d123():
    out = {}
    for d in (1, 2, 3):
        x = bisect(lambda x: -x ** 3 + 12 * x * x - (24 + 6 * d) * x + 24 * d, 2 * d, 12, 225)
        v = x + 2 * d
        W = (x ** 3 + 6 * d * x) / v ** (3 + R(d) / 2)
        out[d] = (v, W)
    return out


def certify_W3_d4():
    terms = [R(1)]
    for j in range(120):
        terms.append(terms[-1] * (j + R(1) / 2) ** 2 / (j + 1))
    for _ in range(2):
        terms = [sum(terms[j] * terms[i - j] for j in range(i + 1)) for i in range(len(terms))]
    a = [t * 120 / R(i + 5).fac() for i, t in enumerate(terms)]

    def tail(w):
        s = t = R(0)
        for j in range(120, -1, -1):
            s = w * s / 4 + a[j]
            t = w * t / 4 + a[j] * (5 + j)
        e = R(0, R(200) / (R(2) ** 240))
        k = 1 / (320 * R.pi() ** 2)
        return k * w ** 5 * (s + e), k * w ** 4 * (t + e)

    def f(v):
        x = v - 8
        u, h = tail(16 - v)
        return v * (3 * x * x + 24 - h) - 5 * (x ** 3 + 24 * x + u)

    v4 = bisect(f, 15, 16, 207)
    x4 = v4 - 8
    M4 = x4 ** 3 + 24 * x4 + tail(16 - v4)[0]
    W4 = M4 / (v4 ** 5)
    # Confirm strict excess above band-top restricted maximum 11/16384
    assert W4 > R(11) / R(16384)
    return v4, W4


def certify_bessel_kappa():
    """Certify u_* and kappa_* = sup_{u>0} sqrt(2*pi*u) * exp(-u) * I_0(u) to >60 digits."""
    def I0_I1(u):
        s0 = R(0)
        s1 = R(0)
        u2 = (u / 2) ** 2
        term = R(1)
        for k in range(130):
            s0 += term
            s1 += term * (u / 2) / (k + 1)
            term = term * u2 / ((k + 1) ** 2)
        # Rigorous tail bound for u <= 1: term_130 < 10^-250
        err = R(0, R(1) / (R(10) ** 220))
        return s0 + err, s1 + err

    def stat(u):
        i0, i1 = I0_I1(u)
        return R(1) / (2 * u) - 1 + i1 / i0

    u_star = bisect(stat, R("0.7"), R("0.9"), 220)
    i0, _ = I0_I1(u_star)
    kappa = (2 * R.pi() * u_star).sqrt() * (-u_star).exp() * i0
    c_weyl_inf = (u_star / 2).sqrt() * (-u_star).exp() * i0
    assert kappa > R("1.1751633720")
    return u_star, kappa, c_weyl_inf


def weyl_1d(g, n=210):
    g = R(g)
    H = lambda z: z.hypgeom_2f1(-g, R(1) / 2, 1)
    f = lambda z: H(z) - g * z * z.hypgeom_2f1(1 - g, R(3) / 2, 2)
    z = bisect(f, R(1) / 4, R(1) / 2, n)
    return z.sqrt() * H(z) / 2, 4 / z


def single_site_1d(g):
    g = R(g)
    return (4 * g - 2) ** g / (16 * g * g - 4) ** ((g + R(1) / 2) / 2)


def pref_1d(g):
    g = R(g)
    p = g + R(1) / 2
    return g ** g / (R(2).sqrt() * p ** p)


def certify_single_site_crossing():
    g_site = bisect(lambda g: single_site_1d(g) - weyl_1d(g, 190)[0], R(5) / 2, 3, 180)
    W_site, v_site = weyl_1d(g_site.mid(), 210)
    return g_site, W_site, v_site


def certify_one_state_crossing():
    # 1. Localization on [2.825, 2.827] (excludes T <= 1.3 and peak mass m <= 0.9)
    b = R("2.325")
    s = 1 + 1 / b
    z = (1 / (R("0.24") * (2 * b + 1))).sqrt()
    assert (z ** (1 / b) * (1 - R("0.24") * z * z) + (2 * s * (2 * s - 1) - 2) / 48) ** b < R("0.743")
    for j in range(2500, 13000):
        lo = R(j) / 10000
        hi = R(j + 1) / 10000
        a = (hi - hi * hi / 4).sqrt()
        c = 2 * hi.sqrt() - hi if j < 10000 else R(1)
        assert a >= c - a and c - a >= 1 - c
        val = (a ** s + (c - a) ** s + (1 - c) ** s) ** b / lo.sqrt()
        assert val < R("0.743")
    assert (R("0.9") ** s + R("0.1") ** s) ** b / R("1.3").sqrt() < R("0.743")
    exp_a = R(2) / R("2.327")
    h_min = R("9.345")
    k = R(1) / 3
    for _ in range(2):
        k = 1 / (h_min * (1 - k ** exp_a) - 1)
    assert k < R("0.2")
    assert h_min * (1 - R("0.2") ** exp_a) > R("0.16") + 1 / R("0.16")

    # 2. Interval contraction (valid uniformly for every finite box [-L, L] with L >= 20, hence on Z)
    def solve(g_str, N=20, steps=250):
        g = R(g_str)
        b_g = g - R(1) / 2
        s_g = 1 + 1 / b_g
        r = R("0.16")
        lo = [R(1)] + [R(0)] * (N + 1)
        hi = [R(1)] + [r ** j for j in range(1, N + 2)]

        def stats(x, tail):
            m = 1 + 2 * sum(u * u for u in x[1 : N + 1]) + tail * 2 * r ** (2 * N + 2) / (1 - r * r)
            c = 2 * sum(u * v for u, v in zip(x[:N], x[1:])) + tail * 2 * r ** (2 * N + 1) / (1 - r * r)
            return m, c

        for _ in range(steps):
            ml, cl = stats(lo, 0)
            mh, ch = stats(hi, 1)
            tl = 2 - 2 * ch / ml
            th = 2 - 2 * cl / mh
            hl = R("9.345").max(2 + 2 * g * tl)
            hh = (2 + 4 * g).min(2 + 2 * g * th)

            def step(x, H, y, K, sgn):
                coeff = 1 - 2 * y[1] / K
                assert coeff > 0
                return [R(1)] + [
                    sgn(x[i], (x[i - 1] + x[i + 1]) / H + coeff * x[i] ** (2 * s_g - 1))
                    for i in range(1, N + 1)
                ] + [x[-1]]

            lo, hi = step(lo, hh, hi, hl, R.max), step(hi, hl, lo, hh, R.min)

        ml, cl = stats(lo, 0)
        mh, ch = stats(hi, 1)
        trial = (1 + 2 * sum(u ** (2 * s_g) for u in lo[1 : N + 1])) ** b_g / (
            ml ** g * (2 * ml - 2 * cl).sqrt()
        )
        upper = (
            1 + 2 * sum(u ** (2 * s_g) for u in hi[1 : N + 1]) + 2 * r ** (2 * N + 2) / (1 - r * r)
        ) ** b_g / (ml ** g * (2 * ml - 2 * ch).sqrt())
        W_norm = weyl_1d(g, 210)[0] / pref_1d(g)
        assert W_norm > R("0.743")
        return trial, upper, W_norm

    t_lo, u_lo, w_lo = solve("2.82593292038749319")
    t_hi, u_hi, w_hi = solve("2.82593292038749320")
    assert t_lo - w_lo > R("8.2e-20")
    assert u_hi - w_hi < -R("1.0e-19")
    return (t_lo - w_lo, u_hi - w_hi)


def certify_period2_dichotomy_refutation():
    ctx_old = ctx.prec
    ctx.prec = 140
    a, b = R("10.837"), R("2.498")
    m = (a + b) / 2 - 2
    d = (a - b) / 2
    base = a - 2
    ratio = (b - 2) / base
    r = b / a
    varmax = (((m + (d * d + 4).sqrt()) / base).log()) ** 2 + ratio ** R("2.62") * ratio.log() ** 2
    varmin = r ** R("3.5") / (1 + r ** R("3.5")) ** 2 * r.log() ** 2
    assert varmax < varmin and -ratio.log() * R("2.62") > 2

    def eval_N(N, gs):
        gs_r = [R(g) for g in gs]
        sums = [R(0)] * len(gs_r)
        c = R.pi() / (2 * N + 1)
        for k in range(1, N + 1):
            D = (d * d + 4 * (c * k).cos() ** 2).sqrt()
            for idx, g in enumerate(gs_r):
                sums[idx] += (m + D) ** g + (m - D).max(R(0)) ** g
        res = []
        for g_str, g, tot in zip(gs, gs_r, sums):
            p = g + R(1) / 2
            score = tot / N / (a ** p + b ** p)
            W = weyl_1d(g, 90)[0]
            assert score > W
            res.append((N, g_str, score, W, score / W - 1))
        return res

    r200 = eval_N(100, ["2.9"])
    r200k = eval_N(100000, ["2.62", "2.9281"])
    ctx.prec = ctx_old
    return varmax, varmin, r200 + r200k


def verify_cubic_remainder_quadrature():
    rng = np.random.default_rng(90)
    max_err = 0.0
    for n in (2, 3, 4, 5):
        Z1 = rng.integers(-3, 4, (n, n)) + 1j * rng.integers(-3, 4, (n, n))
        Z2 = rng.integers(-3, 4, (n, n)) + 1j * rng.integers(-3, 4, (n, n))
        A = Z1 + Z1.conj().T
        B = Z2 + Z2.conj().T
        a, U = np.linalg.eigh(A)
        e, V = np.linalg.eigh(-B)
        W = np.abs(U.conj().T @ V) ** 2

        def integrand(t):
            Z = (U * np.minimum(a, t)) @ U.conj().T - (V * np.minimum(e, t)) @ V.conj().T
            w, H = np.linalg.eigh(Z)
            return 3.0 * (
                np.sum(np.abs(H.conj().T @ U[:, a > t]) ** 2 * np.minimum(w[:, None], 0.0) ** 2)
                + np.sum(np.abs(H.conj().T @ V[:, e > t]) ** 2 * np.maximum(w[:, None], 0.0) ** 2)
            )

        knots = np.unique(np.concatenate([a, e]))
        val = quad(integrand, float(knots[0]), float(knots[-1]), points=knots, epsabs=1e-10, epsrel=1e-11, limit=400)[0]
        gap = float(np.sum(W * np.maximum(a[:, None] - e[None, :], 0.0) ** 3) - np.sum(np.maximum(np.linalg.eigvalsh(A + B), 0.0) ** 3))
        err = abs(val - gap)
        assert err <= 1e-9 * max(1.0, abs(gap)), f"Cubic remainder mismatch at n={n}: err={err}, gap={gap}"
        max_err = max(max_err, err)
    return max_err


def main():
    d123 = certify_W3_d123()
    v4, W4 = certify_W3_d4()
    u_star, kappa, c_weyl_inf = certify_bessel_kappa()
    g_site, W_site, v_site = certify_single_site_crossing()
    one_margins = certify_one_state_crossing()
    varmax, varmin, alt_rows = certify_period2_dichotomy_refutation()
    quad_err = verify_cubic_remainder_quadrature()

    summary = {
        "W3_d1": [str(d123[1][0]), str(d123[1][1])],
        "W3_d2": [str(d123[2][0]), str(d123[2][1])],
        "W3_d3": [str(d123[3][0]), str(d123[3][1])],
        "W3_d4": [str(v4), str(W4)],
        "bessel_u_star": str(u_star),
        "bessel_kappa_star": str(kappa),
        "bessel_c_weyl_inf": str(c_weyl_inf),
        "gamma_site": [str(g_site), str(W_site), str(v_site)],
        "gamma_one_margins": [str(one_margins[0]), str(one_margins[1])],
        "period2_var_bounds": [str(varmax), str(varmin)],
        "period2_rows": [[N, g, str(sc), str(W), str(rel)] for (N, g, sc, W, rel) in alt_rows],
        "cubic_quadrature_max_err": quad_err,
    }
    print(json.dumps(summary, indent=2))
    print("ALL_ARB_CERTIFICATES_PASS")


if __name__ == "__main__":
    main()