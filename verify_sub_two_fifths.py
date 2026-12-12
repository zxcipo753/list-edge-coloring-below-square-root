#!/usr/bin/env python3
"""Exact certificates and finite regression examples for main.tex. Python 3.8+."""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
from pathlib import Path


class Invalid(Exception):
    pass


def check(test, why):
    if not test:
        raise Invalid(why)


controls = []


def reject(label, fn, expected):
    try:
        fn()
    except Invalid as error:
        check(str(error) == expected, "wrong rejection for " + label)
        check(label not in controls, "duplicate mutation")
        controls.append(label)
        return
    raise Invalid("mutation passed: " + label)


def ast_check():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))))
    banned = {"float", "complex", "exec", "eval", "compile", "__import__"}
    counts = (sum(isinstance(x, ast.Assert) for x in nodes),
              sum(isinstance(x, ast.Constant) and isinstance(x.value, (float, complex))
                  for x in nodes),
              sum(isinstance(x, ast.Div) for x in nodes),
              sum(isinstance(x, ast.Call) and
                  (getattr(x.func, "id", "") in banned or
                   getattr(x.func, "attr", "") in banned) for x in nodes))
    check(counts == (0, 0, 0, 0), "AST")
    print("AST 0/0/0/0")


def per(k):
    return Q(k, 1000)


HALF = Q(1, 2)
OLD = Q(49999, 100000)
ALPHA = Q(39, 100)
STOP = Q(123, 200)
FILTER = per(236)
TARGET = per(616)
PINS = (1, 2, 2, 3, 4, 4, 5, 5)
CENTER = (1, 2, 2, 2, 3, 4, 4, 5, 5)


def old_system():
    oldpins = (1, 2, 2, 3, 3)
    maxima = []
    scaled = []
    for j, a in enumerate(oldpins, 2):
        ends = (0, 50011)
        ex = [2 + 110 * (j - 2) - 100000 * a + (j - 1) * t for t in ends]
        maxima.append(max(ex))
        scaled.append(max(e - 2 * t for e, t in zip(ex, ends)))
    check(maxima == [-49987, -99866, -49745, -99624, -49503], "old pins")
    check(max(maxima) < -48000 and max(scaled) == -99998, "old scaled")
    check(60 < 72 and 72 + 5 < 100 < 110 and 101 - 48000 < -40000,
          "old locality and loads")
    check(-49999 + 36 - 60 == -50023 < -50018 and
          -49999 - 24000 + 144 + 240 == -73615 < -50018, "old error")
    check(72 + 120 - 24000 < -1000 and -50018 + 50010 < -7, "old potentials")
    check((72 + 100) * HALF == 86 < 90 and 200 - 100 > 72 and
          2 * 90 < 100000 - 50011, "old tracked tails")
    check(100000 - 50010 == 49990 and 100000 - 50018 == 49982 and
          max(49990, 49982 + 1, 200 + 1) < 49992, "old residue")
    check(2 * 49999 - 100000 == -2 and
          3 * 49999 - 100000 - 1 == 49996 > 49995 > 49992 > 100 > 72,
          "old reserve")
    for s, radius, dynamic, alpha in [(Q(13, 25), Q(1, 25), False, Q(37, 75)),
                                      (Q(7, 13), Q(1, 13), True, Q(19, 39))]:
        check(s == HALF + HALF * radius and 3 * alpha - 1 == 1 - s and
              2 * radius < 1 - s, "old binding")
        check(s == (1 - 6 * radius if dynamic else Q(3, 5) - 2 * radius),
              "old ceiling")
        for t in (Q(0), radius, s):
            a = max(Q(0), radius - t) if dynamic else radius
            for j, power in enumerate(oldpins, 2):
                ell = power - (j - 1) * t - (j - 2) * a
                check(s <= t + HALF * (ell + a), "old linear")
                check(s <= t + ell - 6 * a and ell >= 6 * a and ell > a,
                      "old quadratic")
                if ell == 6 * a:
                    check(not dynamic and j == 6 and t == s, "old open endpoint")
        check(alpha < HALF and 3 * alpha - 1 > radius, "old moment")
    tight = Q(6, 13)
    check(3 * tight - 1 == 2 * tight - Q(7, 13) > Q(2, 13), "tight first use")
    check(3 - 5 * STOP < 0 < 5 - 8 * STOP, "two centers needed for scale")
    print("Source budgets and limiting stops 13/25, 7/13 checked")


def pin_cert(pins=PINS, center=CENTER):
    # Four arm occupancies and the bridge flag exhaust all positional patterns.
    low = [10] * 10
    res = [10] * 10
    cases = Counter()
    for arms in product(range(3), repeat=4):
        for bridge in range(2):
            j = sum(arms) + bridge
            if not j:
                continue
            k = sum(a > 0 for a in arms)
            double = (2 in arms[:2], 2 in arms[2:])
            saving = (k + int(bridge or all(double)) if any(double) else j - 1)
            low[j] = min(low[j], saving)
            cases[j] += 1
            # Specified left center, root at bridge or on a right arm.
            if bridge or any(arms[2:]):
                res[j] = min(res[j], max(saving, k + int(bridge or double[1])))
    check(tuple(low[2:]) == pins, "ordinary pin savings")
    check(all(a >= b for a, b in zip(res[1:], center)), "remote pin savings")
    check(sum(cases.values()) == 161, "role patterns")
    return sum(cases.values())


def projection(ell, a, t):
    # Decay exponents. Positive margins pay all logarithmic factors.
    check(HALF * ell - 2 * a >= per(28), "marked energy")
    check(HALF * ell - 3 * HALF * a >= per(40) > per(20), "weight perturbation")
    check(t + HALF * (ell + a) >= per(618) > TARGET, "linear residual")
    check(t + ell - a >= per(695) > TARGET, "unsmoothed product")
    check(t + ell - 3 * HALF * a >= per(646) > TARGET, "smoothed product")
    check(ell - a >= per(80) > per(40), "center floor")
    check(a >= 0 and HALF * a <= a and ell > 0, "moment and radius")
    # (23), (32)-(42): absorbed terms relative to the displayed bounds.
    check(ell > 4 * a and ell > 3 * a and ell > 2 * a and ell > a,
          "absorption powers")
    check(2 * a - ell < 0 and a - HALF * ell < 0, "mark operator")
    check(a + 4 * a - 2 * ell <= 2 * a - ell, "row marked second moment")
    check(4 * a - 3 * ell <= 2 * a - 2 * ell, "forced and mixed changes")
    check(3 * a - 3 * HALF * ell <= a - ell, "operator column cost")
    check(2 * a - ell <= 3 * HALF * a - HALF * ell, "forced potential")
    check(HALF * a + 2 * a - 3 * HALF * ell <= HALF * a + a - ell,
          "conditional centering")
    check(HALF * a - 3 * HALF * ell <= a - ell, "diagonal correction")
    # (38), including changes of sparse weights.
    check(HALF * a - HALF * ell <= a - HALF * ell and
          2 * a - ell < 0 and 3 * HALF * a - HALF * ell < 0, "local energy")


def budget(alpha=ALPHA, stop=STOP, radius=FILTER, target=TARGET, center=CENTER):
    check(alpha < Q(2, 5) < OLD < HALF, "comparison")
    check(0 < radius < stop < target and 5 - 8 * stop > 0,
          "stop versus terminal degree")
    check(target < per(618), "deficiency target")
    row = 0
    for t in (Q(0), radius, stop):
        a = max(0, radius - t)
        ordinary = [power - (j - 1) * t - (j - 2) * a
                    for j, power in enumerate(PINS, 2)]
        remote = [power - (j - 1) * (t + a)
                  for j, power in enumerate(center, 1)]
        if t <= radius:
            check(min(ordinary) == 1 - t and min(remote) >= 1, "early envelope")
        check(min(remote) >= min(ordinary), "remote envelope")
        for value in ordinary:
            projection(value, a, t)
            row += 1
        check(min(ordinary) >= per(80), "minimum decay")
        if t == stop:
            check(min(ordinary) == per(80), "terminal pin")
        for k in (Q(0), radius, stop):
            if k <= t:
                check(max(0, radius - k) + k - t <= a, "transition discount")
        for total, largest, cap in [(1, 0, per(386)), (per(1170), per(260), per(556))]:
            check(t + a + largest < total, "tracking concentration")
            check(max(total - stop, total - target, a + largest) < cap,
                  "tracked holes")
    check(Q(9, 64) < Q(1, 4) and Q(991, 1000) * 500 + 2 * Q(99, 100) < 500,
          "schedule")
    check(2 * alpha < 1 and 2 * alpha > alpha > radius, "reserve probability")
    check(4 * alpha - 1 > per(558) > per(556) > radius, "two donor supply")
    check(3 * alpha - 1 < per(260) and per(260) > radius, "resource tail")
    check(3 * alpha <= per(1170) and 2 * alpha < per(1170), "resource sum")
    check(Q(24, 1000) < 1 and per(558) * 2 > per(558) + per(556),
          "last local lemma")
    check(1 - stop < per(386) < alpha and 1 - per(386) == per(614),
          "missed vertices")
    check(8 * alpha > 0 and 16 > 8 and alpha + stop > 1, "graph slack")
    return row


def endpoint(delta, log_power=1024, charge=64):
    """Affine certificate for the full interval in (58), including its closure."""
    check(0 <= delta <= Q(1, 64), "endpoint interval")
    a0 = Q(1, 4) - delta
    s = Q(5, 8) - Q(3, 4) * delta
    d = Q(5, 8) - Q(5, 8) * delta
    alpha = Q(3, 8) + delta
    cap1 = Q(3, 8) + Q(7, 8) * delta
    cap2 = HALF + Q(31, 8) * delta
    supply = HALF + Q(63, 16) * delta
    check(alpha < Q(2, 5) and 0 < a0 < s <= d, "ordered parameters")
    check(1 - s + Q(1, 8) * delta == cap1 and d - s == Q(1, 8) * delta,
          "variable stop margin")
    check(5 - 8 * s == 6 * delta, "two-center terminal scale")
    check(3 * alpha - s + Q(1, 8) * delta == cap2, "variable hole cap")
    check(4 * alpha - 1 - supply == supply - cap2 == Q(1, 16) * delta,
          "variable switch margin")
    check(2 * alpha - 1 <= -Q(7, 32) and 3 * alpha - 1 <= Q(11, 64) < Q(1, 4),
          "variable reserve tails")
    check(2 * alpha > a0 and 4 * alpha - 1 > a0 and Q(1, 4) - a0 == delta,
          "first-layer tails")
    check(all(x - (j - 1) * a0 >= 1 for j, x in enumerate(CENTER, 1)),
          "restricted pins variable")
    terminals = [Q(3, 8) + Q(3, 4) * delta, Q(3, 4) + Q(3, 2) * delta,
                 Q(1, 8) + Q(9, 4) * delta, HALF + 3 * delta, Q(7, 8) + Q(15, 4) * delta,
                 Q(1, 4) + Q(9, 2) * delta, Q(5, 8) + Q(21, 4) * delta, 6 * delta]
    check(terminals == [p - (j - 1) * s for j, p in enumerate(PINS, 2)],
          "terminal pin table")
    check(min(terminals) == 6 * delta, "terminal minimum")
    rows = 0
    for t in (Q(0), a0, s):
        a = max(0, a0 - t)
        ordinary = [x - (j - 1) * t - (j - 2) * a for j, x in enumerate(PINS, 2)]
        remote = [x - (j - 1) * (t + a) for j, x in enumerate(CENTER, 1)]
        check(min(remote) >= min(ordinary), "full pin comparison")
        if t <= a0:
            check(min(ordinary) == 1 - t, "initial envelope")
        for ell in ordinary:
            check(ell >= ell - a >= 6 * delta, "floor inequality")
            check(HALF * ell - 2 * a >= 2 * delta, "spectral headroom")
            check(HALF * ell - 3 * HALF * a >= 3 * delta, "variable perturbation")
            check(t + HALF * (ell + a) >= Q(5, 8) - HALF * delta ==
                  d + Q(1, 8) * delta, "variable linear residual")
            check(t + ell - a >= t + ell - 3 * HALF * a >=
                  Q(5, 8) + 3 * HALF * delta >= d + Q(1, 8) * delta,
                  "variable quadratic residual")
            check(ell - 4 * a >= 4 * delta and ell - 3 * a >= 6 * delta,
                  "all operator absorptions")
            rows += 1
        for tot, size, limit in ((1, 0, cap1), (3 * alpha, Q(1, 4), cap2)):
            check(t + a + size - tot <= -Q(1, 4), "mass tracking ratio")
            check(tot - d <= tot - s <= limit - Q(1, 8) * delta and
                  a + size <= limit - Q(1, 8) * delta, "variable mass margins")
    check(5 + 8 * (4 + 2 + 1) + 2 == 63 <= charge, "log pin budget")
    check(charge + 4 + 2 + 1 <= 71 and 4 + 2 + HALF * charge <= 38 and
          2 + 2 + HALF * charge <= 36, "log preliminary budget")
    check(2 + HALF * charge <= 34 and 4 + charge <= 68, "log correction budget")
    check(2 * log_power > 38 and log_power > 36 and 4 * log_power > 71 and
          2 * log_power > 2 and 6 * log_power > charge, "log operator margins")
    check(Q(log_power, 8) > 68 and Q(log_power, 16) > 4 and log_power > 5,
          "log endpoint slack")
    return rows


def endpoint_tests():
    # At each of the three t endpoints all tests are affine in delta.
    rows = sum(endpoint(d) for d in [Q(), Q(1, 64)])
    small = Q(1, 10000)
    endpoint(small)
    check(Q(3, 8) + small == Q(3751, 10000) < ALPHA, "rational corollary")
    check(1024 * Q(7, 8) == 896, "logarithmic missed set")
    check(Q(2, 5) - Q(3751, 10000) == Q(249, 10000) and
          OLD - Q(3751, 10000) == Q(12489, 100000) and
          HALF - Q(3751, 10000) == Q(1249, 10000), "headline gaps")
    reject("forgot pin transitions", lambda: endpoint(small, charge=55), "log pin budget")
    reject("insufficient logarithmic budget", lambda: endpoint(small, log_power=512),
           "log endpoint slack")
    print("Endpoint family", rows, "affine rows, log power 1024, rational alpha 3751/10000")



def schedule():
    # Outward rounding on a grid for the initial cubic recurrence.
    n = 1 << 96
    lo = hi = n
    den = 100 * n * n
    steps = 0
    while lo * 32 > n:
        lo = (lo * den - lo ** 3) // den
        hi = (hi * den - hi ** 3 + den - 1) // den
        steps += 1
        check(steps <= 2 ** 16, "cubic deadline")
    check(hi * 32 <= n and 40 * lo > n and 30 * hi < n, "cubic bracket")
    rho = Q(1, 100)
    check(1 - rho - Q(1, 30) > Q(9, 10), "center mass")
    check(Q(2, 3) * Q(1, 30) * Q(10, 9) < Q(1, 16), "initial center load")
    check(12 * 2 ** 5 * 2 == 6 * 2 ** 7, "center orientation")
    check(1 - 22 * rho > HALF, "isolation coin")
    # Exact multiscale path expansion for both types of pins.
    u = 1 - rho
    for start in (1, 2):
        for origin in range(start, 10):
            for times in combinations(range(11), origin - start):
                state = origin
                actual = Q(1)
                comparison = u ** (11 * (1 - origin))
                for i in range(11):
                    if i in times:
                        state -= 1
                        comparison *= u ** (10 - i)
                    else:
                        actual *= u ** (1 - state)
                check(actual <= comparison and state == start, "path discount")
    print("Cubic crossing at layer", steps, "and pin transitions checked")



def layer(edges, weights, gamma=Q(1, 100)):
    """Enumerate raw marks, integrating irrelevant isolation coins."""
    n = len(edges)
    ids = range(n)
    nbrs = [tuple(j for j in ids if i != j and edges[i] & edges[j]) for i in ids]
    rates = [2 * gamma * w for w in weights]
    coins = []
    for row in nbrs:
        p = Q(1)
        for j in row:
            p *= 1 - rates[j]
        check(p >= HALF, "coin probability")
        coins.append(Q(1, 2 * p))
    dist = defaultdict(Q)
    for marks in product((0, 1), repeat=n):
        prob = Q(1)
        for j in ids:
            prob *= rates[j] if marks[j] else 1 - rates[j]
        alone = [i for i in ids if marks[i] and not any(marks[j] for j in nbrs[i])]
        for bits in product((0, 1), repeat=len(alone)):
            chosen = []
            mass = prob
            for i, bit in zip(alone, bits):
                mass *= coins[i] if bit else 1 - coins[i]
                if bit:
                    chosen.append(i)
            dist[tuple(chosen)] += mass
    check(sum(dist.values()) == 1, "layer mass")
    for i in ids:
        check(sum(p for chosen, p in dist.items() if i in chosen) == gamma * weights[i],
              "marginal")
        for j in range(i):
            joint = sum(p for S, p in dist.items() if i in S and j in S)
            if j in nbrs[i]:
                check(joint == 0, "intersecting outputs")
            else:
                value = gamma ** 2 * weights[i] * weights[j]
                for k in set(nbrs[i]) & set(nbrs[j]):
                    value *= Q(1, 1 - rates[k])
                check(joint == value, "common blocker correction")
    return dist


def free_set(edges, chosen):
    return set().union(*edges) - set().union(*(edges[i] for i in chosen))


def selection_test(inverse=True):
    # A nine-leaf label with two center indices and a fresh layer of supplements.
    edges = [frozenset(range(11))] + [frozenset([i]) for i in (9, 10)]
    w = Q(1)
    law = layer(edges, [w, Q(0), Q(0)])
    check(law[(0,)] == Q(1, 100), "full option")
    # Two overlapping real options, supplemented at every smaller degree.
    # Use rank three here so all raw configurations and coins can be enumerated.
    real = [(0, 1, 3), (1, 2, 4)]
    e = [frozenset(x) for x in real] + [frozenset([x]) for x in range(5)]
    w = [Q(1, 3), Q(1, 4)]
    target = [Q(1)] * 3 + [Q(2, 3)] * 2
    w += [d - sum(v for ed, v in zip(e[:2], w) if j in ed) for j, d in enumerate(target)]
    law = layer(e, w)
    avail = [(free_set(e, kept), p) for kept, p in law.items()]
    for x, d in enumerate(target):
        check(sum(p for free, p in avail if x in free) == 1 - d * Q(1, 100),
              "uniform survival")
    q = Q(99, 100)
    den = [sum(p for free, p in avail if ed <= free) for ed in e]
    if not inverse:
        den[0] = q * q * (1 - target[3] * Q(1, 100))
    mean = [Q()] * 3
    for free, prob in avail:
        for x in range(3):
            if x not in free:
                continue
            mean[x] += prob * (sum(q * w[i] * Q(1, den[i]) for i, ed in enumerate(e)
                                   if x in ed and ed <= free) - 1)
    check(mean == [0] * 3, "exact joint denominator")
    return len(law)


def rank_eleven():
    # One real option, nine ordinary singletons and two center singletons.
    # Conditional on the real mark being absent all singletons are isolated.
    theta = Q(1, 100)
    w = Q(2, 5)
    beta = Q(3, 4)
    p = 2 * theta * w
    singles = [1 - w] * 9 + [beta - w] * 2
    absence = Q(1)
    for b in singles:
        absence *= 1 - 2 * theta * b
    check(absence >= HALF, "rank eleven blocking")
    real = p * absence * Q(1, 2 * absence)
    check(real == w * theta, "thinned real option")
    dist = Counter()
    for mask in product((0, 1), repeat=11):
        mass = 1 - p
        for i, bit in enumerate(mask):
            rate = theta * singles[i] * Q(1, 1 - p)
            mass *= rate if bit else 1 - rate
        dist[mask] += mass
    dist[(0,) * 11] += p - real
    dist[(1,) * 11] += real
    check(sum(dist.values()) == 1, "supplemented law")
    q = 1 - theta
    center = 1 - theta * beta
    den = dist[(0,) * 11]
    check(den != (q ** 9) * (center ** 2), "dependence visible")
    for i, a in enumerate([q] * 9 + [center] * 2):
        surv = sum(mass for mask, mass in dist.items() if not mask[i])
        check(surv == a, "rank eleven marginal")
        if i < 9:
            expected = den * q * w * Q(1, den) + singles[i] * surv
            check(expected == surv, "rank eleven exact centering")
    return len(dist)


def one_edit(allow=1):
    edges = [set(e) for e in ((0, 1, 2), (3, 4, 5), (0, 3, 6),
                                (1, 7, 8), (2, 9, 10), (4, 11, 12), (5, 13, 14))]
    nbr = [{j for j, g in enumerate(edges) if g != e and g & e} for e in edges]
    total = 0
    for mask in product((0, 1), repeat=7):
        marked = {j for j, b in enumerate(mask) if b}
        eligible = {i for i in marked if len(nbr[i] & marked) <= allow}
        check(all(sum(v in edges[i] for i in eligible) <= 2 for v in range(15)),
              "sparse eligible measure")
        for j in range(7):
            after = marked ^ {j}
            isolated = {i for i in after if not nbr[i] & after}
            check(isolated <= eligible | (after - marked), "one-edit domination")
            total += 1
    return total


def multi_layer():
    # Two disjoint distinguished triples and one common blocking triple.
    e = [frozenset(t) for t in ((0, 1, 2), (3, 4, 5), (0, 3, 6), (6, 7, 8))]
    g = Q(1, 100)
    w = [HALF] * len(e)
    law = layer(e, w, g)
    check(law[(0, 1)] + law.get((0, 1, 3), Q()) > (g * HALF) ** 2,
          "genuine common blocker")
    mass = defaultdict(Q)
    for a, b, c in product(law, repeat=3):
        old = set()
        accepted = []
        for S in (a, b, c):
            stage = [i for i in S if not (e[i] & old)]
            for i in stage:
                old.update(e[i])
            accepted.append(tuple(stage))
        out = accepted[1] + accepted[2]
        mass[(accepted[0], tuple(sorted(out)))] += law[a] * law[b] * law[c]
    check(sum(mass.values()) == 1, "multiple layers")
    prob = [sum(v for (_, B), v in mass.items() if i in B) for i in range(len(e))]
    thin = [Q(min(prob), p) for p in prob]
    final = defaultdict(Q)
    for (A, B), v in mass.items():
        for bits in product((0, 1), repeat=len(B)):
            t = v
            for i, bit in zip(B, bits):
                t *= thin[i] if bit else 1 - thin[i]
            final[(A, tuple(i for i, bit in zip(B, bits) if bit))] += t
    check(sum(final.values()) == 1, "thinned law")
    for i in range(len(e)):
        check(sum(v for (_, B), v in final.items() if i in B) == min(prob),
              "unprotected marginal")
        check(sum(v for (A, _), v in final.items() if i in A) == g * HALF,
              "protected marginal")
    for x in range(9):
        check(sum(p for (A, B), p in final.items() if x in free_set(e, A + B)) ==
              1 - sum(x in ed for ed in e) * (min(prob) + g * HALF),
              "chronological survival")
    joint = sum(p for (A, B), p in final.items()
                if {0, 1} <= set(B) and 7 in free_set(e, A + B))
    check(joint > 0, "two frozen centers with free leaf")
    print("Exact selection outcomes", selection_test(), "three-layer histories", len(law) ** 3)


def add(x, y, k=1):
    return [a + k * b for a, b in zip(x, y)]


def scale(x, k):
    return [a * k for a in x]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def conv(x, y):
    n = len(x)
    return [sum(a * y[(j - i) % n] for i, a in enumerate(x) if a)
            for j in range(n)]


def poly_mul(f, g):
    v = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            v[i + j] += a * b
    return v


def poly_add(f, g, k=1):
    v = [Q(0)] * max(len(f), len(g))
    for i, x in enumerate(f):
        v[i] += x
    for i, y in enumerate(g):
        v[i] += k * y
    return v


def poly_ring(f, P):
    ident = [1] + [0] * (len(P) - 1)
    v = [Q()] * len(P)
    for a in reversed(f):
        v = add(conv(v, P), ident, a)
    return v


def filters(P, R, scale_h=1):
    # Chebyshev recurrence, including the removable singularity at zero.
    arg = [Q(1), -Q(2, 9)]
    last, cur, total = [Q(1)], arg, [Q(1)]
    for _ in range(R):
        total = poly_add(total, cur, 2)
        last, cur = cur, poly_add(scale(poly_mul(arg, cur), 2), last, -1)
    h = scale(total, Q(scale_h, 2 * R + 1))
    check(h[0] == 1 and len(h) == R + 1, "filter at nullspace")
    g = scale(h[1:], -1)
    ident = [1] + [0] * (len(P) - 1)
    hv, gv = poly_ring(h, P), poly_ring(g, P)
    check(add(conv(P, gv), hv) == ident, "matrix polynomial identity")
    return hv, gv


def template(shift=0):
    # Root distances from the actual incidence tree, including each arm position.
    tree = [(0, 1, 2), (3, 4, 5), (0, 3, 6),
            (1, 7, 8), (2, 9, 10), (4, 11, 12), (5, 13, 14)]
    dist = Counter()
    for v in range(6, 15):
        reached = {v}
        for i in range(1, 6):
            more = {x for edge in tree if reached.intersection(edge) for x in edge}
            dist[i] += len((more - reached).intersection(range(6, 15)))
            reached = more
    check(+dist == Counter({1: 8, 3: 32, 5: 32}), "tree profile")
    coeff = [Q(1)] + [Q(dist[i], 9 * (2 ** i)) for i in range(1, 6)]
    coeff[3] += shift
    check(sum(x * ((-1) ** i) for i, x in enumerate(coeff)) == 0, "kernel preservation")
    check(sum(x * (2 ** i) for i, x in enumerate(coeff)) == 9, "row mass")
    check(all(i * x >= 0 and (i % 2 == 1 or x == 0)
              for i, x in enumerate(coeff) if i) and coeff[1] == Q(4, 9),
          "spectral derivative")
    return coeff


def triple_graph(n):
    triples = sorted({frozenset((i, (i + a) % n, (i + b) % n))
                      for a, b in ((1, 3), (4, 9)) for i in range(n)},
                     key=lambda f: tuple(sorted(f)))
    inc = [[f for f in triples if y in f] for y in range(n)]
    check(all(len(row) == 6 for row in inc), "cyclic regularity")
    check(max(sum(y in f for f in inc[x]) for x, y in combinations(range(n), 2)) == 1,
          "cyclic pair bound")
    return triples, inc


def rooted_config(f, g, bridge, arms):
    check(f.isdisjoint(g), "centers distinct")
    check(len(f & bridge) == len(g & bridge) == 1 and len(bridge - (f | g)) == 1,
          "bridge endpoints")
    core = f | g
    check(len(arms) == 4 and all(len(a & core) == 1 for a in arms), "arm attachment")
    new = [bridge] + list(arms)
    check(all(not a & b for a, b in combinations(new, 2)), "new triples intersect")
    union = set().union(*new)
    check(core <= union and len(union - core) == 9, "coverage")
    vals = [(x * x + x + 1) % 13 - 6 for x in range(100)]
    check(sum(sum(vals[x] for x in a) for a in new) -
          sum(vals[x] for x in core) == sum(vals[x] for x in union - core), "signed energy")
    return tuple(sorted(union - core))


def configs(f, g, triples, inc):
    groups = Counter()
    core = f | g
    for bridge in triples:
        if len(bridge & f) != 1 or len(bridge & g) != 1:
            continue
        active = sorted(core - bridge)
        options = [[a for a in inc[x] if len(a & core) == 1 and not a & bridge]
                   for x in active]
        for arms in product(*options):
            if len(set().union(*arms)) != 12:
                continue
            E = rooted_config(f, g, bridge, arms)
            groups[E] += 2 * 2 ** 2 * 2 ** 4
    return groups



def rotations(pair, n):
    f, g = pair
    return {frozenset([frozenset((x + i) % n for x in f),
                       frozenset((x + i) % n for x in g)]) for i in range(n)}


def cyclic_correction():
    # Translation orbits of unordered disjoint center pairs. The second
    # equally likely state also protects a disjoint, equivariantly chosen triple.
    n, D = 23, 6
    triples, inc = triple_graph(n)
    pairset = {frozenset([f, g]) for f, g in combinations(triples, 2) if not f & g}
    count = len(pairset)
    paths = []
    for f, g in combinations(triples, 2):
        if frozenset([f, g]) not in pairset:
            continue
        orb = rotations((f, g), n)
        check(len(orb) == n and orb <= pairset, "translation orbit")
        pairset.difference_update(orb)
        extra = next(a for a in triples if not a & (f | g))
        opts = configs(f, g, triples, inc)
        paths.append((f | g, extra, opts))
    check(not pairset and n * len(paths) == count, "pair partition")
    root_count = 9 * sum(sum(o.values()) for _, _, o in paths)
    norm = 9 * (2 * D) ** 7
    check(0 < root_count < norm, "malformed correction")
    singleton = 1 - Q(root_count, norm)
    q = Q(2 * n - 12 - 3, 2 * n)
    ring_one = [Q(1)] + [Q()] * (n - 1)
    N = [Q(sum(y in f for f in inc[0]), D) if y else Q(0) for y in range(n)]
    check(sum(N) == 2, "base adjacency")
    for x in range(n):
        for y in range(n):
            if x != y:
                check(N[(x - y) % n] == Q(sum(y in f for f in inc[x]), D), "circulant")
    P = poly_ring(template(), N)
    A = add(P, ring_one, -1)
    hv, gv = filters(P, 4)
    T = conv(gv, A)
    check(conv(P, T) == add(A, conv(hv, A), -1), "Gram residual")
    for R in (1, 2, 3, 7):
        filters(P, R)
    outcomes = []
    total_d, total_z, active = Q(), Q(), 0
    max_abs = Q()
    for core, extra, opts in paths:
        all_rows = []
        for block in (frozenset(), extra):
            free = set(range(n)) - core - block
            rows = [[((x,), singleton)] for x in range(n)]
            for E, copies in opts.items():
                prob = Q(1 if extra.intersection(E) else 2, 2 * count)
                value = q * Q(copies, norm) * Q(1, prob)
                for x in E:
                    if (set(E) - {x}) <= free:
                        rows[x].append((E, value))
            r = [sum(w for _, w in row) - 1 for row in rows]
            d = [v if x in free else Q() for x, v in enumerate(r)]
            z = scale(conv(T, d), Q(1, q))
            total_d += sum(d)
            total_z += sum(z[x] for x in free)
            active += len(free)
            check(conv(P, z) == scale(conv(add(A, conv(hv, A), -1), d), Q(1, q)),
                  "filtered degree vector")
            all_rows.append((free, rows, r, d, z))
        outcomes.append((extra, opts, all_rows))
    check(total_d == 0, "exact mean degree")
    check(active == q * n * 2 * len(paths), "exact occupancy")
    k_single = Q(total_z, active)
    corrected = 0
    conditional = 0
    nonzero = 0
    total_new_error = Q()
    for extra, opts, states in outcomes:
        k = {(x,): k_single for x in range(n)}
        for E in opts:
            samples = [sum(z[x] for x in E) for free, _, _, _, z in states if set(E) <= free]
            k[E] = Q(sum(samples), len(samples))
            check(sum(t - k[E] for t in samples) == 0, "edge conditioning")
            conditional += int(len(set(samples)) > 1)
        for free, rows, r, d, z in states:
            Pz = conv(P, z)
            Ad = conv(A, d)
            hAd = conv(hv, Ad)
            F = [sum(w * (sum(z[j] for j in E) - k[E]) for E, w in row) - Pz[x]
                 for x, row in enumerate(rows)]
            v = [Q(a, 1 + b) for a, b in zip(F, r)]
            cached = {}
            for x in sorted(free):
                direct = Q(-1)
                Lr = Q()
                Lv = Q()
                for E, w in rows[x]:
                    if E not in cached:
                        change = sum(z[j] - r[j] - v[j] for j in E) - k[E]
                        cached[E] = change
                        max_abs = max(max_abs, abs(change))
                    direct += w * (1 + cached[E])
                    Lr += w * sum(r[j] for j in E if j != x)
                    Lv += w * sum(v[j] for j in E if j != x)
                predicted = -r[x] ** 2 - Lr + (Ad[x] - hAd[x]) * Q(1, q) - Lv
                check(direct == predicted, "second correction")
                total_new_error += F[x] + Pz[x]
                corrected += 1
                nonzero += int(direct != 0 and v[x] != 0 and z[x] != 0)
    check(total_new_error == 0, "full flag centering")
    check(conditional > 0 and nonzero > 0 and 0 < max_abs < 1, "genuine corrections")
    print("Cyclic triples", len(triples), "center pairs", count,
          "valid labeled configurations", root_count * n // 9)
    print("Corrected surviving rows modulo translations", corrected,
          "nonconstant conditional samples", conditional)
    return P



def padding(D, slope=2):
    n = 2 * D + 1
    check(gcd(n, slope) == 1, "cross-part inverse")
    count = 0
    for deficit in range(D + 1):
        degrees = Counter()
        pairs = Counter()
        for j in range(deficit):
            for i in range(n):
                e = ((0, i), (1, (i + j) % n), (2, (i + slope * j) % n))
                degrees.update(e)
                pairs.update(combinations(e, 2))
                count += 1
        check(all(degrees[x] == deficit for x in product(range(3), range(n))),
              "padding regularity")
        check(all(k == 1 for k in pairs.values()), "padding pair")
    return count


def switch(choices, reserved, holes, taken, donors):
    check(set(choices) == set(holes), "missed job")
    check(not set(holes).intersection(taken), "already assigned")
    used = set()
    occupied = set()
    out = {j: e for j, e in taken.items() if not j.startswith("pad")}
    for a, (pair, protect) in choices.items():
        check(pair in holes[a], "not offered")
        check(len(protect) == 2 and len(set(protect)) == 2, "two witnesses")
        for x, f in zip(pair, protect):
            check(f in taken and x in taken[f], "wrong witness")
            check(f not in used, "reused protection")
            used.add(f)
            if f.startswith("pad"):
                continue
            P = donors[f]
            check(len(set(P)) == 2 and set(P) <= reserved, "not reserved")
            check(not occupied.intersection(P), "reserve clash")
            occupied.update(P)
            out[f] = P
        out[a] = pair
    check(len(set().union(*out.values())) == 2 * len(out), "matching clash")
    return out


def switches():
    t = {"j": (1, 11), "k": (2, 12), "l": (3, 13), "pad0": (4, 14, 15),
         "m": (5, 16), "pad1": (6, 17, 18), "untouched": (7, 19)}
    h = {"a": [(1, 2), (3, 4)], "b": [(3, 4), (5, 6), (11, 12)]}
    d = {"j": (20, 21), "k": (22, 23), "l": (24, 25), "m": (26, 27)}
    reserved = set(range(20, 28))
    check(all(a in d or a.startswith("pad") or a == "untouched" for a in t),
          "protected supply")
    good = {"a": ((1, 2), ("j", "k")), "b": ((3, 4), ("l", "pad0"))}
    completed = switch(good, reserved, h, t, d)
    check(completed["untouched"] == t["untouched"] and len(completed) == 7,
          "unchanged protected complement")
    ok = 0
    for left, right in product(*h.values()):
        if set(left) & set(right):
            continue
        witnesses = [tuple(next(j for j, old in t.items() if x in old) for x in pair)
                     for pair in (left, right)]
        if set(witnesses[0]) & set(witnesses[1]):
            continue
        switch({"a": (left, witnesses[0]), "b": (right, witnesses[1])}, reserved, h, t, d)
        ok += 1
    check(ok == 4, "simultaneous options")

    def mutate(c=good, r=reserved, jobs=h, donor=d):
        return switch(c, r, jobs, t, donor)
    reject("one protected edge twice",
           lambda: mutate({"a": ((1, 2), ("j", "j")), "b": good["b"]}), "two witnesses")
    reject("reuse across holes",
           lambda: mutate({"a": good["a"], "b": ((11, 12), ("j", "k"))}),
           "reused protection")
    reject("omitted hole", lambda: mutate({"a": good["a"]}), "missed job")
    reject("illegal pair", lambda: mutate(jobs={"a": [(1, 6)], "b": h["b"]}), "not offered")
    reject("incorrect endpoint",
           lambda: mutate({"a": ((1, 2), ("l", "k")), "b": good["b"]}),
           "wrong witness")
    reject("missing reserve", lambda: mutate(r=reserved - {22}), "not reserved")
    reject("common spare inside option",
           lambda: mutate(donor=dict(d, k=(21, 23))), "reserve clash")
    reject("common spare across options",
           lambda: mutate(donor=dict(d, l=(21, 25))), "reserve clash")
    print("Padding triples", sum(padding(D) for D in range(1, 13)),
          "simultaneous switch patterns", ok)


def edge_reduction():
    # Five jobs include a parallel pair. End slots with a common color
    # collide precisely when the colored edges are incident.
    edges = [(0, 1), (1, 0), (0, 2), (1, 3), (2, 3)]
    lists = [(0, 1, 2), (0, 1, 3), (1, 2, 3), (0, 2, 3), (0, 1, 3)]
    options = [[frozenset(((x, c), (y, c))) for c in L]
               for (x, y), L in zip(edges, lists)]
    check(all(len(set().union(*o)) == 2 * len(o) for o in options), "proper color classes")
    check(max(Counter(a for job in options for a in job).values()) == 2, "parallel pairs")
    valid = 0
    for colors in product(*lists):
        proper = all(colors[i] != colors[j] or not set(edges[i]) & set(edges[j])
                     for i, j in combinations(range(len(edges)), 2))
        chosen = [options[i][lists[i].index(c)] for i, c in enumerate(colors)]
        matching = len(set().union(*chosen)) == 2 * len(edges)
        check(proper == matching, "edge-slot equivalence")
        valid += int(matching)
    check(0 < valid < 243, "test diversity")
    print("Parallel-edge assignments", 243, "proper", valid)


def negative(P):
    reject("announced endpoint", lambda: budget(alpha=Q(2, 5)), "comparison")
    reject("constant terminal degree", lambda: budget(stop=Q(5, 8), target=per(630)),
           "stop versus terminal degree")
    reject("deficit outlives stop", lambda: budget(target=per(614)),
           "stop versus terminal degree")
    reject("insufficient options", lambda: budget(alpha=per(389)), "two donor supply")
    reject("oversized reserve loads", lambda: budget(alpha=per(391)), "resource sum")
    reject("lost suppression", lambda: projection(Q(1), per(200), Q()), "linear residual")
    reject("excessive operator moment", lambda: projection(Q(1), per(260), Q()),
           "marked energy")
    reject("unjustified pin", lambda: pin_cert((1, 2, 3) + PINS[3:]), "ordinary pin savings")
    reject("wrong remote role", lambda: pin_cert(center=(1, 3) + CENTER[2:]),
           "remote pin savings")
    reject("ignored unique blocker", lambda: one_edit(0), "one-edit domination")
    reject("independent flag denominator", lambda: selection_test(False),
           "exact joint denominator")
    reject("broken polynomial normalization", lambda: filters(P, 3, 2), "filter at nullspace")
    reject("missing cubic walks", lambda: template(-Q(4, 9)), "kernel preservation")
    reject("nonunit padding slope", lambda: padding(4, 3), "cross-part inverse")
    reject("ambiguous middle-to-last copies", lambda: padding(3, 1), "padding pair")
    f, g = frozenset(range(3)), frozenset(range(3, 6))
    bridge = frozenset((0, 3, 6))
    arms = [frozenset(a) for a in ((1, 7, 8), (2, 9, 10), (4, 11, 12), (5, 13, 14))]
    rooted_config(f, g, bridge, arms)
    reject("two points in one matching center",
           lambda: rooted_config(f, f, frozenset((0, 1, 6)), arms), "centers distinct")
    reject("forbidden bridge", lambda: rooted_config(f, g, frozenset((0, 1, 3)), arms),
           "bridge endpoints")
    reject("repeated leaf", lambda: rooted_config(f, g, bridge,
           arms[:-1] + [frozenset((5, 8, 14))]), "new triples intersect")
    reject("wrong center arm", lambda: rooted_config(f, g, bridge,
           arms[:-1] + [frozenset((5, 1, 14))]), "arm attachment")
    check(len(controls) >= 12, "control count")
    print("Distinct semantic rejections", len(controls))


def main():
    ast_check()
    old_system()
    print("Leaf patterns", pin_cert(), "affine endpoint rows", budget())
    print("alpha", ALPHA, "stop", STOP, "correction target", TARGET)
    endpoint_tests()
    schedule()
    multi_layer()
    print("Rank-eleven survival states", rank_eleven(), "one-mark changes", one_edit())
    P = cyclic_correction()
    switches()
    edge_reduction()
    negative(P)
    print("PASS")


if __name__ == "__main__":
    main()

