#!/usr/bin/env python3
"""
Single-Command Exact Rational & Lean 4.36.0 Kernel Verifier
===========================================================
Verifies all four spherical-energy disproofs in this repository with
ZERO external Python dependencies (stdlib only) and ZERO floating-point trust:

  1. C_182 = E_7 U E_7* on S^6 (f(r) = (1 + r)^{-54}, plus n = 52, 53, 55)
  2. N = 9  on S^2 (D_{3h} staggered & eclipsed, f_9(r) = 1/(1+r) + (1/2000)*(33/(25r))^100)
  3. N = 10 on S^2 (D_{4d} staggered & D_{4h} eclipsed, f_{10}(r) = r^{-8})
  4. N = 14 on S^2 (D_{6d} staggered & D_{6h} eclipsed, f_{14}(r) = 1/r + (1/12)*(41/(50r))^15)

In full mode (default), also performs a static trust audit (zero `sorry`,
zero `axiom`, zero `native_decide`, zero external `import`) and runs `lean`
on all four zero-Mathlib Lean 4.36.0 certificates in `lean/`.

Usage:
  python python/verify_all.py             # Exact Python + all 4 Lean 4 kernel certs
  python python/verify_all.py --no-lean   # Exact Python verification only (~1-2 s)
"""

import argparse
import itertools
import math
import re
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path


# =============================================================================
# Shared Exact Rational Utilities
# =============================================================================

def isqrt_lo(q: Fraction, D: int) -> Fraction:
    """Exact rational lower bound floor(D * sqrt(q)) / D <= sqrt(q), verified by squaring."""
    assert q >= 0 and D > 0
    s = math.isqrt((q.numerator * D * D) // q.denominator)
    res = Fraction(s, D)
    assert res * res <= q
    return res


def isqrt_hi(q: Fraction, D: int) -> Fraction:
    """Exact rational upper bound ceil(D * sqrt(q)) / D >= sqrt(q), verified by squaring."""
    assert q >= 0 and D > 0
    s = math.isqrt((q.numerator * D * D) // q.denominator)
    if Fraction(s, D) ** 2 < q:
        s += 1
    res = Fraction(s, D)
    assert res * res >= q
    return res


def verify_unit_sphere_S2(pts, name: str):
    """Verify every point lies strictly on S^2 and all unordered pairs are distinct."""
    N = len(pts)
    for i, (x, y, z) in enumerate(pts):
        assert x * x + y * y + z * z == 1, f"{name}[{i}] is not on S^2!"
    dists = []
    for i in range(N):
        xi, yi, zi = pts[i]
        for j in range(i + 1, N):
            xj, yj, zj = pts[j]
            r = (xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2
            assert r > 0, f"{name} contains duplicate points ({i}, {j})!"
            dists.append(r)
    assert len(dists) == N * (N - 1) // 2
    return dists


# =============================================================================
# PART 1: C_182 = E_7 U E_7* on S^6 (f(r) = (1 + r)^{-54})
# =============================================================================

def build_C182_exact():
    """
    Construct C_182 = E_7 U E_7* on S^6 directly from the 240 roots of E_8 (scaled by 2),
    projecting orthogonally to r_0 = (1, 1, 0^6) and normalizing both orbits to S^6.
    """
    e8 = []
    for i, j in itertools.combinations(range(8), 2):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                v = [0] * 8
                v[i] = 2 * s1
                v[j] = 2 * s2
                e8.append(v)
    for signs in itertools.product((-1, 1), repeat=8):
        if sum(1 for x in signs if x < 0) % 2 == 0:
            e8.append(list(signs))
    assert len(e8) == 240

    E7, E7s = [], []
    seen7, seen7s = set(), set()
    for v in e8:
        dot2 = v[0] + v[1]
        w2 = [2 * v[0] - dot2, 2 * v[1] - dot2] + [2 * v[k] for k in range(2, 8)]
        if all(x == 0 for x in w2):
            continue
        if dot2 == 0:
            rep = (Fraction(v[0] - v[1], 4), tuple(Fraction(v[k], 4) for k in range(2, 8)))
            if rep not in seen7:
                seen7.add(rep)
                E7.append(rep)
        else:
            rep = (Fraction(v[0] - v[1], 6), tuple(Fraction(v[k], 6) for k in range(2, 8)))
            if rep not in seen7s:
                seen7s.add(rep)
                E7s.append(rep)
    assert len(E7) == 126 and len(E7s) == 56
    return E7, E7s


def build_Y182_exact(E7_raw, E7s_raw):
    """Construct the exact Q(sqrt(2), sqrt(3)) witness Y_182 from five unit fractions."""
    T1 = Fraction(1, 150)
    DP = Fraction(-1, 55)
    DM = Fraction(1, 55)
    T2 = Fraction(-1, 1000)
    T3 = Fraction(-1, 160)

    u1, v1 = Fraction(2 * T1, 1 + T1 * T1), Fraction(1 - T1 * T1, 1 + T1 * T1)

    def stereo_abc(p, q, r):
        lam = Fraction(-(2 * p + 2 * q + 4 * r), p * p + q * q + 2 * r * r)
        return Fraction(1) + lam * p, Fraction(1) + lam * q, Fraction(1) + lam * r

    ap, bp, cp = stereo_abc(Fraction(1), Fraction(5), Fraction(-3) + DP)
    am, bm, cm = stereo_abc(Fraction(1), Fraction(5), Fraction(-3) + DM)
    u2, v2 = Fraction(2 * T2, 1 + 3 * T2 * T2), Fraction(1 - 3 * T2 * T2, 1 + 3 * T2 * T2)
    c4, s4 = Fraction(3 - 2 * T3 * T3, 3 + 2 * T3 * T3), Fraction(6 * T3, 3 + 2 * T3 * T3)

    assert u1 * u1 + v1 * v1 == 1
    assert ap * ap + bp * bp + 2 * cp * cp == 4
    assert am * am + bm * bm + 2 * cm * cm == 4
    assert 3 * u2 * u2 + v2 * v2 == 1
    assert 3 * c4 * c4 + 2 * s4 * s4 == 3

    E7_new = []
    for a0, b in E7_raw:
        if a0 == 0 and abs(b[0]) == Fraction(1, 2) and abs(b[1]) == Fraction(1, 2):
            sg1 = 1 if b[0] > 0 else -1
            sg2 = 1 if b[1] > 0 else -1
            E7_new.append((
                Fraction(sg1 * sg2) * u1,
                (Fraction(sg1, 2) * v1, Fraction(sg2, 2) * v1,
                 Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
            ))
        elif abs(a0) == Fraction(1, 2):
            sg0 = 1 if a0 > 0 else -1
            sg1 = 1 if b[0] > 0 else -1
            sg2 = 1 if b[1] > 0 else -1
            aa, bb, cc = (ap, bp, cp) if sg0 * sg1 * sg2 > 0 else (am, bm, cm)
            E7_new.append((a0 * aa, (b[0] * bb, b[1] * bb, b[2] * cc, b[3] * cc, b[4] * cc, b[5] * cc)))
        else:
            E7_new.append((a0, b))

    E7s_new = []
    for a0, b in E7s_raw:
        if a0 == 0:
            sg1 = 1 if b[0] > 0 else -1
            sg2 = 1 if b[1] > 0 else -1
            E7s_new.append((Fraction(sg1 * sg2) * u2, tuple(x * v2 for x in b)))
        elif abs(b[0]) == Fraction(1, 3) or abs(b[1]) == Fraction(1, 3):
            sg0 = 1 if a0 > 0 else -1
            if abs(b[0]) == Fraction(1, 3):
                sg1 = 1 if b[0] > 0 else -1
                nb = (Fraction(sg1, 3) * c4, Fraction(sg0 * sg1, 3) * s4,
                      Fraction(0), Fraction(0), Fraction(0), Fraction(0))
            else:
                sg2 = 1 if b[1] > 0 else -1
                nb = (Fraction(sg0 * sg2, 3) * s4, Fraction(sg2, 3) * c4,
                      Fraction(0), Fraction(0), Fraction(0), Fraction(0))
            E7s_new.append((a0 * c4, nb))
        else:
            E7s_new.append((a0, b))

    return E7_new, E7s_new


def verify_C182_S6():
    S3_LO = Fraction(17320508, 10**7)
    S3_HI = Fraction(17320509, 10**7)
    assert S3_LO > 0 and S3_LO * S3_LO < 3 < S3_HI * S3_HI

    E7_C, E7s_C = build_C182_exact()
    E7_Y, E7s_Y = build_Y182_exact(E7_C, E7s_C)

    for name, (e7, e7s) in (("C_182", (E7_C, E7s_C)), ("Y_182", (E7_Y, E7s_Y))):
        assert len(e7) == 126 and len(e7s) == 56
        for a0, b in e7:
            assert a0 * a0 + 2 * sum(x * x for x in b) == 1, f"{name} E7 point off S^6"
        for a0, b in e7s:
            assert 3 * a0 * a0 + 6 * sum(x * x for x in b) == 1, f"{name} E7* point off S^6"

    def dist_hist(e7, e7s):
        hist = Counter()
        for i in range(len(e7)):
            a1, b1 = e7[i]
            for j in range(i + 1, len(e7)):
                a2, b2 = e7[j]
                dot = a1 * a2 + 2 * sum(x * y for x, y in zip(b1, b2))
                hist[(2 - 2 * dot, Fraction(0))] += 1
        for i in range(len(e7s)):
            a1, b1 = e7s[i]
            for j in range(i + 1, len(e7s)):
                a2, b2 = e7s[j]
                dot = 3 * a1 * a2 + 6 * sum(x * y for x, y in zip(b1, b2))
                hist[(2 - 2 * dot, Fraction(0))] += 1
        for i in range(len(e7)):
            a1, b1 = e7[i]
            for j in range(len(e7s)):
                a2, b2 = e7s[j]
                coef = a1 * a2 + 2 * sum(x * y for x, y in zip(b1, b2))
                hist[(Fraction(2), -2 * coef)] += 1
        assert sum(hist.values()) == 16471
        return hist

    hC = dist_hist(E7_C, E7s_C)
    hY = dist_hist(E7_Y, E7s_Y)

    # Verify canonical 8-distance spectrum of C_182 = E_7 U E_7*
    expected_C = Counter({
        (Fraction(2), Fraction(-2, 3)): 1512,
        (Fraction(1), Fraction(0)): 2016,
        (Fraction(4, 3), Fraction(0)): 756,
        (Fraction(2), Fraction(0)): 7812,
        (Fraction(8, 3), Fraction(0)): 756,
        (Fraction(3), Fraction(0)): 2016,
        (Fraction(2), Fraction(2, 3)): 1512,
        (Fraction(4), Fraction(0)): 91,
    })
    assert hC == expected_C, f"C_182 distance histogram mismatch: {hC}"

    # Verify spherical 5-design moments in exact Q(sqrt(3)) arithmetic
    def q3_pow(a, k):
        r0, r1 = Fraction(1), Fraction(0)
        for _ in range(k):
            r0, r1 = r0 * a[0] + 3 * r1 * a[1], r0 * a[1] + r1 * a[0]
        return r0, r1

    for k in range(1, 7):
        s0, s1 = Fraction(182), Fraction(0)
        for (p, q), cnt in hC.items():
            t0, t1 = q3_pow((1 - p / 2, -q / 2), k)
            s0 += 2 * cnt * t0
            s1 += 2 * cnt * t1
        assert s1 == 0
        if k <= 5:
            expected_m = Fraction(0) if k % 2 == 1 else (
                Fraction(182 * 182, 7) if k == 2 else Fraction(182 * 182 * 3, 63)
            )
            assert s0 == expected_m, f"5-design check failed at k={k}"
        else:
            assert s0 - Fraction(182 * 182 * 15, 7 * 9 * 11) == Fraction(350, 297)

    def energy_bounds(hist, exp_n):
        E_lo, E_hi = Fraction(0), Fraction(0)
        for (p, q), cnt in hist.items():
            r_lo = p + q * S3_LO if q >= 0 else p + q * S3_HI
            r_hi = p + q * S3_HI if q >= 0 else p + q * S3_LO
            assert 0 < r_lo <= r_hi
            E_lo += cnt * (Fraction(2) / (1 + r_hi)) ** exp_n
            E_hi += cnt * (Fraction(2) / (1 + r_lo)) ** exp_n
        return E_lo, E_hi

    EC_lo, EC_hi = energy_bounds(hC, 54)
    EY_lo, EY_hi = energy_bounds(hY, 54)
    assert EY_hi < EC_lo
    for n in (52, 53, 55):
        c_lo, _ = energy_bounds(hC, n)
        _, y_hi = energy_bounds(hY, n)
        assert y_hi < c_lo

    print("[PASS] C_182 = E_7 U E_7* on S^6:")
    print(f"       Canonical 8-distance spectrum & exact spherical 5-design verified (6th-moment excess = 350/297)")
    print(f"       f_54(r) = (2/(1+r))^54: E(Y_182) <= {float(EY_hi):.12f} < {float(EC_lo):.12f} <= E(C_182)")
    print(f"       Certified gap > {float(EC_lo - EY_hi):.12f} (also certified for n = 52, 53, 55)")


# =============================================================================
# PART 2: N = 9 on S^2 (D_{3h} staggered & eclipsed)
# =============================================================================

Y9_EXACT = [
    (Fraction(1, 1),          Fraction(0, 1),          Fraction(0, 1)),
    (Fraction(-1491, 2741),   Fraction(2300, 2741),    Fraction(0, 1)),
    (Fraction(-1491, 2741),   Fraction(-2300, 2741),   Fraction(0, 1)),
    (Fraction(-341, 541),     Fraction(0, 1),          Fraction(420, 541)),
    (Fraction(-341, 541),     Fraction(0, 1),          Fraction(-420, 541)),
    (Fraction(30352, 88673),  Fraction(55545, 88673),  Fraction(62100, 88673)),
    (Fraction(30352, 88673),  Fraction(-55545, 88673), Fraction(62100, 88673)),
    (Fraction(30352, 88673),  Fraction(55545, 88673),  Fraction(-62100, 88673)),
    (Fraction(30352, 88673),  Fraction(-55545, 88673), Fraction(-62100, 88673)),
]


def f9(r: Fraction) -> Fraction:
    assert r > 0
    return Fraction(1, 1) / (1 + r) + Fraction(1, 2000) * (Fraction(33, 25) / r) ** 100


def verify_N9_S2():
    # Verify X_9(a) distance identity at a = 9/25 in Q(sqrt(3))
    rho_t, z_t, a_t = Fraction(4, 5), Fraction(3, 5), Fraction(9, 25)
    pts_t = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(-1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(-1, 2), Fraction(-1, 2), Fraction(0)),
        (rho_t / 2, rho_t / 2, z_t), (rho_t / 2, -rho_t / 2, z_t), (-rho_t, Fraction(0), z_t),
        (rho_t / 2, rho_t / 2, -z_t), (rho_t / 2, -rho_t / 2, -z_t), (-rho_t, Fraction(0), -z_t),
    ]
    d9 = Counter()
    for i in range(9):
        for j in range(i + 1, 9):
            dx = pts_t[i][0] - pts_t[j][0]
            dy = pts_t[i][1] - pts_t[j][1]
            dz = pts_t[i][2] - pts_t[j][2]
            d9[dx * dx + 3 * dy * dy + dz * dz] += 1
    assert d9 == Counter({
        Fraction(3): 3, 3 * (1 - a_t): 6, 4 * a_t: 3, 3 + a_t: 6, 2 - rho_t: 12, 2 + 2 * rho_t: 6
    })

    dists = verify_unit_sphere_S2(Y9_EXACT, "Y9")
    E_Y9 = sum(f9(r) for r in dists)
    U9 = Fraction(12091992356026, 10**12)
    assert E_Y9 < U9

    # Staggered boundaries & eclipsed full elimination
    rho_left = Fraction(774, 1000)
    assert rho_left * rho_left <= Fraction(3, 5) and 12 * f9(2 - rho_left) > U9
    assert 6 * f9(Fraction(9, 10)) > U9
    rho_ecl = Fraction(447, 1000)
    assert rho_ecl * rho_ecl <= Fraction(1, 5) and 6 * f9(2 - 2 * rho_ecl) > U9
    assert 6 * f9(Fraction(3, 5)) > U9

    def interval_LB(lo, hi):
        rho_lo = isqrt_lo(1 - hi, 10**6)
        rho_hi = isqrt_hi(1 - lo, 10**6)
        return (
            3 * f9(Fraction(3)) + 6 * f9(3 * (1 - lo)) + 3 * f9(4 * hi)
            + 6 * f9(3 + hi) + 12 * f9(2 - rho_lo) + 6 * f9(2 + 2 * rho_hi)
        )

    stack = [(Fraction(2, 5), Fraction(7, 10))]
    ivs, min_lb = [], None
    while stack:
        lo, hi = stack.pop()
        lb = interval_LB(lo, hi)
        if lb > U9:
            ivs.append((lo, hi))
            min_lb = lb if min_lb is None or lb < min_lb else min_lb
        else:
            mid = (lo + hi) / 2
            stack.append((mid, hi))
            stack.append((lo, mid))
    ivs.sort()
    assert ivs[0][0] == Fraction(2, 5) and ivs[-1][1] == Fraction(7, 10)
    assert all(ivs[k][1] == ivs[k + 1][0] for k in range(len(ivs) - 1))

    print(f"[PASS] N = 9 on S^2 (D_{{3h}} staggered & eclipsed):")
    print(f"       E(Y_9) = {float(E_Y9):.12f} < U_9 = {float(U9):.12f} < LB = {float(min_lb):.12f} ({len(ivs)} subintervals)")


# =============================================================================
# PART 3: N = 10 on S^2 (D_{4d} staggered & D_{4h} eclipsed)
# =============================================================================

Y10_EXACT = [
    (Fraction(-1979, 18021), Fraction(-2000, 18021),  Fraction(17800, 18021)),
    (Fraction(-427, 3573),   Fraction(-440, 3573),    Fraction(-3520, 3573)),
    (Fraction(4631, 5369),   Fraction(300, 5369),     Fraction(2700, 5369)),
    (Fraction(123, 1877),    Fraction(1620, 1877),    Fraction(940, 1877)),
    (Fraction(-1911, 2089),  Fraction(440, 2089),     Fraction(720, 2089)),
    (Fraction(3383, 16617),  Fraction(-15200, 16617), Fraction(200, 573)),
    (Fraction(1539, 2461),   Fraction(1560, 2461),    Fraction(-1120, 2461)),
    (Fraction(-51, 109),     Fraction(408, 545),      Fraction(-256, 545)),
    (Fraction(-8123, 11877), Fraction(-8200, 11877),  Fraction(-2800, 11877)),
    (Fraction(1719, 2281),   Fraction(-1080, 2281),   Fraction(-1040, 2281)),
]


def f10(r: Fraction) -> Fraction:
    assert r > 0
    return Fraction(1, 1) / (r ** 8)


def verify_N10_S2():
    dists = verify_unit_sphere_S2(Y10_EXACT, "Y10")
    E_Y10 = sum(f10(r) for r in dists)
    U10 = Fraction(4445, 1000)
    assert E_Y10 < U10

    s2_lo, s2_hi = isqrt_lo(Fraction(2), 10**6), isqrt_hi(Fraction(2), 10**6)
    assert 8 * f10(2 + Fraction(1, 10) - s2_lo * Fraction(19, 20)) > U10
    assert 8 * f10(2 - 2 * isqrt_lo(Fraction(1, 2), 10**6)) > U10
    # Eclipsed D_{4h} over all a in (0, 1):
    assert 4 * f10(Fraction(44, 50)) > U10
    assert Fraction(469, 1000) ** 2 <= Fraction(11, 50)
    assert 8 * f10(2 - 2 * Fraction(469, 1000)) > U10

    def interval_LB(lo, hi):
        z_lo, z_hi = isqrt_lo(lo, 10**6), isqrt_hi(hi, 10**6)
        return (
            1 * f10(Fraction(4)) + 8 * f10(2 - 2 * z_lo) + 8 * f10(2 + 2 * z_hi)
            + 8 * f10(2 * (1 - lo)) + 4 * f10(4 * (1 - lo))
            + 8 * f10(2 + 2 * hi - s2_lo * (1 - hi)) + 8 * f10(2 + 2 * hi + s2_hi * (1 - hi))
        )

    stack = [(Fraction(1, 20), Fraction(1, 2))]
    ivs, min_lb = [], None
    while stack:
        lo, hi = stack.pop()
        lb = interval_LB(lo, hi)
        if lb > U10:
            ivs.append((lo, hi))
            min_lb = lb if min_lb is None or lb < min_lb else min_lb
        else:
            mid = (lo + hi) / 2
            stack.append((mid, hi))
            stack.append((lo, mid))
    ivs.sort()
    assert ivs[0][0] == Fraction(1, 20) and ivs[-1][1] == Fraction(1, 2)
    assert all(ivs[k][1] == ivs[k + 1][0] for k in range(len(ivs) - 1))

    print(f"[PASS] N = 10 on S^2 (D_{{4d}} staggered & D_{{4h}} eclipsed, f(r) = r^-8):")
    print(f"       E(Y_10) = {float(E_Y10):.10f} < U_10 = {float(U10):.10f} < LB = {float(min_lb):.10f} ({len(ivs)} subintervals)")


# =============================================================================
# PART 4: N = 14 on S^2 (D_{6d} staggered & D_{6h} eclipsed)
# =============================================================================

Y14_EXACT = [
    (Fraction(0, 1),         Fraction(0, 1),          Fraction(1, 1)),
    (Fraction(0, 1),         Fraction(0, 1),          Fraction(-1, 1)),
    (Fraction(9091, 10909),  Fraction(600, 10909),    Fraction(6000, 10909)),
    (Fraction(3263, 6737),   Fraction(5700, 6737),    Fraction(1500, 6737)),
    (Fraction(-43, 117),     Fraction(88, 117),       Fraction(64, 117)),
    (Fraction(-9091, 10909), Fraction(-600, 10909),   Fraction(6000, 10909)),
    (Fraction(-3263, 6737),  Fraction(-5700, 6737),   Fraction(1500, 6737)),
    (Fraction(43, 117),      Fraction(-88, 117),      Fraction(64, 117)),
    (Fraction(4299, 5701),   Fraction(2100, 5701),    Fraction(-3100, 5701)),
    (Fraction(-579, 9421),   Fraction(7900, 9421),    Fraction(-5100, 9421)),
    (Fraction(-459, 541),    Fraction(260, 541),      Fraction(-120, 541)),
    (Fraction(-4299, 5701),  Fraction(-2100, 5701),   Fraction(-3100, 5701)),
    (Fraction(579, 9421),    Fraction(-7900, 9421),   Fraction(-5100, 9421)),
    (Fraction(459, 541),     Fraction(-260, 541),     Fraction(-120, 541)),
]


def f14(r: Fraction) -> Fraction:
    assert r > 0
    return Fraction(1, 1) / r + Fraction(1, 12) * (Fraction(41, 50) / r) ** 15


def verify_N14_S2():
    dists = verify_unit_sphere_S2(Y14_EXACT, "Y14")
    E_Y14 = sum(f14(r) for r in dists)
    U14 = Fraction(58157, 1000)
    assert E_Y14 < U14

    s3_lo, s3_hi = isqrt_lo(Fraction(3), 10**6), isqrt_hi(Fraction(3), 10**6)
    assert 12 * f14(2 + Fraction(1, 10) - s3_lo * Fraction(19, 20)) > U14
    assert 12 * f14(Fraction(3, 5)) > U14
    assert 6 * f14(Fraction(12, 25)) > U14

    def interval_LB_D6d(lo, hi):
        z_lo, z_hi = isqrt_lo(lo, 10**6), isqrt_hi(hi, 10**6)
        return (
            1 * f14(Fraction(4)) + 12 * f14(2 - 2 * z_lo) + 12 * f14(2 + 2 * z_hi)
            + 12 * f14(1 - lo) + 12 * f14(3 * (1 - lo)) + 6 * f14(4 * (1 - lo))
            + 12 * f14(2 + 2 * hi - s3_lo * (1 - hi)) + 12 * f14(2 + 2 * hi)
            + 12 * f14(2 + 2 * hi + s3_hi * (1 - hi))
        )

    def interval_LB_D6h(lo, hi):
        z_lo, z_hi = isqrt_lo(lo, 10**6), isqrt_hi(hi, 10**6)
        return (
            7 * f14(Fraction(4)) + 12 * f14(2 - 2 * z_lo) + 12 * f14(2 + 2 * z_hi)
            + 12 * f14(1 - lo) + 12 * f14(3 * (1 - lo)) + 6 * f14(4 * (1 - lo))
            + 6 * f14(4 * hi) + 12 * f14(1 + 3 * hi) + 12 * f14(3 + hi)
        )

    def subdivide(a0, b0, lb_fn):
        stack = [(a0, b0)]
        ivs, min_lb = [], None
        while stack:
            lo, hi = stack.pop()
            lb = lb_fn(lo, hi)
            if lb > U14:
                ivs.append((lo, hi))
                min_lb = lb if min_lb is None or lb < min_lb else min_lb
            else:
                mid = (lo + hi) / 2
                stack.append((mid, hi))
                stack.append((lo, mid))
        ivs.sort()
        assert ivs[0][0] == a0 and ivs[-1][1] == b0
        assert all(ivs[k][1] == ivs[k + 1][0] for k in range(len(ivs) - 1))
        return ivs, min_lb

    ivs_d6d, min_d6d = subdivide(Fraction(1, 20), Fraction(2, 5), interval_LB_D6d)
    ivs_d6h, min_d6h = subdivide(Fraction(3, 25), Fraction(2, 5), interval_LB_D6h)

    print(f"[PASS] N = 14 on S^2 (D_{{6d}} staggered & D_{{6h}} eclipsed):")
    print(f"       E(Y_14) = {float(E_Y14):.10f} < U_14 = {float(U14):.10f}")
    print(f"       D_{{6d}} LB = {float(min_d6d):.10f} ({len(ivs_d6d)} subintervals); D_{{6h}} LB = {float(min_d6h):.10f} ({len(ivs_d6h)} subintervals)")


# =============================================================================
# PART 5: Static Audit & Lean 4.36.0 Kernel Execution
# =============================================================================

LEAN_FILES = [
    "N9_S2_Cert.lean",
    "N10_S2_Cert.lean",
    "N14_S2_Cert.lean",
    "C182_S6_Cert.lean",
]

FORBIDDEN_PATTERNS = [
    (r"(?m)^\s*import\b", "external import"),
    (r"(?m)^\s*axiom\b", "custom axiom declaration"),
    (r"\bsorry\b", "sorry placeholder"),
    (r"\bnative_decide\b", "native_decide (unverified compiler trust)"),
    (r"\badmit\b", "admit placeholder"),
]


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments /- ... -/ and line comments -- ... for accurate static audit."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def verify_lean_certificates(repo_root: Path):
    lean_dir = repo_root / "lean"
    print("\n=== LEAN 4 KERNEL AUDIT (ZERO MATHLIB / ZERO NATIVE_DECIDE / ZERO SORRY) ===")
    ver = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True)
    print(f"[INFO] {ver.stdout.strip()}")

    for fname in LEAN_FILES:
        fpath = lean_dir / fname
        assert fpath.is_file(), f"Missing Lean certificate: {fpath}"
        raw = fpath.read_text(encoding="utf-8")
        code_only = strip_lean_comments(raw)
        for pat, desc in FORBIDDEN_PATTERNS:
            m = re.search(pat, code_only)
            assert m is None, f"{fname}: forbidden construct ({desc}) found: {m.group(0)!r}"

        t0 = time.perf_counter()
        proc = subprocess.run(["lean", str(fpath)], capture_output=True, text=True)
        dt = time.perf_counter() - t0
        if proc.returncode != 0:
            print(f"[FAIL] {fname} exited with code {proc.returncode} ({dt:.2f}s)")
            print(proc.stdout)
            print(proc.stderr)
            sys.exit(proc.returncode)
        print(f"[PASS] {fname} (exit 0, {dt:.2f}s, 0 sorry / 0 axiom / 0 native_decide / 0 import)")
        for line in proc.stdout.strip().splitlines():
            if line.strip():
                print(f"       {line.strip()}")
        if proc.stderr.strip():
            print(f"[WARN] stderr from {fname}:\n{proc.stderr.strip()}")


def main():
    parser = argparse.ArgumentParser(
        description="Verify all four spherical-energy disproofs (exact Fraction + Lean 4.36.0)."
    )
    parser.add_argument(
        "--no-lean",
        action="store_true",
        help="Run only the exact Python Fraction verification (skip Lean kernel execution).",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    print("=== EXACT RATIONAL VERIFICATION (PYTHON STDLIB FRACTION, 0 FLOATING-POINT TRUST) ===")
    verify_C182_S6()
    verify_N9_S2()
    verify_N10_S2()
    verify_N14_S2()

    if not args.no_lean:
        repo_root = Path(__file__).resolve().parent.parent
        verify_lean_certificates(repo_root)

    print(f"\nALL VERIFICATIONS PASSED in {time.perf_counter() - t_start:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
