#!/usr/bin/env python3
"""Exact finite checks for main.tex. Independent of random seeds and optimization."""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from pathlib import Path

RANKS = (3, 4, 5, 6, 7, 8, 10)
ZERO = F(0)
ONE = F(1)


class FailedCheck(ValueError):
    pass


def check(value, label):
    if not value:
        raise FailedCheck(label)


def syntax_counts():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    banned = {"float", "complex", "exec", "eval", "compile", "__import__"}
    counts = [0] * 4
    for node in ast.walk(tree):
        counts[0] += isinstance(node, ast.Assert)
        counts[1] += isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
        counts[2] += isinstance(node, ast.Div)
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", None))
            counts[3] += name in banned
    return tuple(counts)


def pin_table(a, mexp, powers):
    return tuple(tuple(-h + (l - 2) * mexp + max(ZERO, (l - 1 - u) * a)
                       for l, h in enumerate(powers, 2)) for u in range(3))


def triple_limits(a=F(515, 1000), m=F(36, 1000), rad=F(35, 1000),
                  powers=(1, 2, 2, 3, 3), separate=True):
    rows = pin_table(a, m, powers)
    caps = (F(270, 1000), F(790, 1000), F(999, 1000))
    check(rad < m, "local lemma growth")
    check(a + F(1, 1000) <= F(516, 1000), "deficit exponent")
    for u, row in enumerate(rows):
        check(max(row + (-ONE,)) < -caps[u], "pair envelope")
    lam, plam, p2lam = caps
    if not separate:
        plam = (lam + p2lam) * F(1, 2)
    check(m + 2 * rad - lam * F(1, 2) < -F(2, 100), "small potentials")
    check((m - p2lam) * F(1, 2) - rad < -F(516, 1000), "filtered residual")
    check(2 * m + 4 * rad - plam < -F(516, 1000), "quadratic residual")
    check(m - lam < -F(1, 100), "center error floor")
    check(1 - a > m, "tracked codegree")
    for j in range(5):
        check(powers[j] == 1 + (j + 1) // 2, "root-arm majorant")
    return rows


def geometry(k, t, s, ell):
    r = k - 1
    check(s == r * t + 1 and ell == k * (s - t), "net gain")
    check(s + t - 1 == k * t, "tree incidences")
    check(ell == r * (s - t + 1) + (r - 1) * (t - 1), "leaf positions")
    at = F(s, ell - 1)
    check(F(r, r * r - 1) - at ==
          F(1, (r * r - 1) * ((r * r - 1) * t + r)), "limit difference")
    return at


def larger_limits(k, t, a):
    r = k - 1
    s = r * t + 1
    ell = k * (s - t)
    at = geometry(k, t, s, ell)
    nu = min(at - a, F(1, 2) - a) * F(1, 4)
    check(nu > 0 and a > F(1, r), "strict path slack")
    check(a + nu < F(1, 2), "initial scalar concentration")
    check(2 * a + 8 * nu <= 1, "pair baseline")
    for l in range(2, ell + 1):
        h = max(ONE, at * (l - 1))
        for u in (0, 2):
            for end in (ZERO, a):
                decay = h - end * (l - 1 - u)
                target = 4 * nu if not u else 2 * a + 8 * nu
                check(decay >= target, "pin endpoint")
    check(F(r * r - 1, r) >= 2 and at * (r * r - 1) < r, "gap savings")
    for width in range(1, t + 1):
        for count in range(max(1, width - 1), r * width + 1):
            check(at * (r * count - width) <= count, "proper component")
    return ell


def reserve_limits(r, a, b, xi):
    h = ONE - (r - 1) * b
    f = 2 - r * b
    kap = 2 - (2 * r - 1) * b
    moment = F(36, 1000) if r == 2 else ZERO
    check(0 < xi < h and (1 - xi) * a > b, "growing codegree")
    check(F(1, r) < b < a, "surplus exponent")
    check(f < 1 and f - h == 1 - b > 0, "sparse reserve")
    check(kap == h + f - 1 == 2 * h - b, "candidate exponent")
    check(kap > (F(455, 1000) if r == 2 else F(r - 2, r * r - 1)), "switch supply")
    check(2 * h < 1 and 2 * h - xi > moment, "reserve slot tails")
    check(1 - (r - 2) * b + f - 1 == 2 * h, "first use load")
    check(2 * h - a * (1 - xi) < kap and 2 * moment < kap, "hole loads")
    check(a + moment < 1, "tracked error")
    check(h - xi > 0 and 1 - b > 0, "local reserve tests")


def exponents():
    rows = triple_limits()
    expected = ((-485, -934, -383, -832, -281),
                (-1000, -1449, -898, -1347, -796),
                (-1000, -1964, -1413, -1862, -1311))
    check(tuple(tuple(x * 1000 for x in row) for row in rows) == expected, "table 46")
    endpoints = 0
    for k in RANKS:
        r = k - 1
        gain = F(1, r * (r * r - 1))
        eta = F(1, 200 * r * r)
        alpha = F(103, 200) if k == 3 else F(1, r) + 9 * F(1, 10) * gain
        check(alpha * (1 - eta) > F(1, r) + gain * F(1, 12), "unified exponent")
        if k == 3:
            b = F(514, 1000)
            reserve_limits(r, alpha, b, eta)
            geometry(k, 1, 3, 6)
            endpoints += 30
        else:
            check(F(r, r * r - 1) == F(1, r) + gain, "gap")
            for t in (1, 2, 3, 6, 10, 23):
                at = F(r * t + 1, (r * r - 1) * t + r)
                a = F(1, 2) * (F(1, r) + at)
                endpoints += 4 * (larger_limits(k, t, a) - 1)
            a = F(1, r) + F(19, 20) * gain
            endpoints += 4 * (larger_limits(k, 10, a) - 1)
            larger_limits(k, 6, alpha)
            reserve_limits(r, a, alpha, eta)
        for t in range(1, 32):
            for s in range(t + 1, r * t + 2):
                x, y = r * t - s + 1, r * s - t + 1
                check(y - x == k * (s - t) and x >= 0, "partial exposure identity")
                check(F(s, y - 1) < F(1, r - 1), "tree thinning threshold")
                if k == 4:
                    check(2 * s - y + 1 == t - s, "square root obstruction")
    check(ONE - F(3, 8) == F(5, 8), "triple list limit")
    return endpoints


def log_budget(match=256, surplus=260, envelope=30, moment=4, pair=200):
    # Powers of X in (52)-(59). The terms from (58) for u>=3,
    # v<=u have an affine majorant with strictly negative slope.
    check(moment > 2, "growing dependency radius")
    check(pair - 4 > 6, "uniform pattern errors")
    check(3 + moment + 6 < 15, "Young bound in mixed recursion")
    check(max(4, F(3 + moment, 2)) < 5, "degree tail")
    check(5 - F(pair, 2) < -20, "scaled degree budget")
    check(3 + 15 - pair < -10, "center recurrence error")
    check(3 - 5 < 0 and 2 * 3 - 20 < 0, "stationary growth")
    check(F(moment + 2, 2) + 1 <= 4 and 3 + 8 < 12, "tracked recurrence")
    check(19 + 4 + 1 + 2 < envelope, "transition schedules")
    check(2 * envelope - (match - 1) < 0, "high pin slope")
    check(6 * envelope - 2 * (match - 1) < -pair, "critical leaf count")
    check(match + 2 < surplus, "logarithmic switch margin")


def mixed_pins():
    log_budget()
    tested = 0
    for k in RANKS[1:]:
        r = k - 1
        alpha = F(r, r * r - 1)
        check(2 * alpha <= F(3, 4), "low pins")
        check((1 - F(1, r * r)) * r * alpha == 1, "codegree boundary")
        check(1 - (r - 1) * alpha == F(1, r + 1), "slot reserve concentration")
        check(2 - (2 * r - 1) * alpha == F(r - 2, r * r - 1) > 0, "switch power")
        for t in (1, 2, 6, 11, 31):
            s = r * t + 1
            ell = k * (s - t)
            at = geometry(k, t, s, ell)
            check((alpha - at) * t <= 1, "path length")
            q = 1 - F(1, 8 * (ell + t))
            check(q ** (ell + t) >= F(7, 8), "survival denominator")
            for u, v in product(range(ell + 1), range(t + 1)):
                j = u + v
                if j < 2:
                    continue
                tested += 1
                h = max(1, at * (u - 1), v - 1)
                check(19 * (j - 2) + 4 * j + v + 3 <= 30 * j, "schedule absorption")
                if u <= 2 and v <= 2:
                    check(h >= 1 and 30 * j <= 120, "bounded source")
                    check(h - alpha * max(0, u - 1) >= 1 - alpha, "unscaled source")
                elif v >= 3 and v >= u:
                    check(30 * j <= 60 * v <= 90 * (v - 1), "many centers")
                    check(h - alpha * max(0, u - 1) - F(v - 1, 8) >= F(v - 1, 2) >= 1,
                          "power after log absorption")
                else:
                    check(u >= 3 and u >= v, "remaining source")
                    check(h >= at * (u - 1) and 3 - u <= 0, "scaled source")
                    check(30 * j - 255 * (u - 1) <= -330, "many leaves")
    return tested


def add(*rows):
    return tuple(sum(x) for x in zip(*rows))


def scale(c, row):
    return tuple(c * x for x in row)


def circ(a, b):
    n = len(a)
    return tuple(sum(a[i] * b[(j - i) % n] for i in range(n)) for j in range(n))


def unit(n):
    return (ONE,) + (ZERO,) * (n - 1)


def psd(matrix):
    n = len(matrix)
    z = [list(row) for row in matrix]
    if any(z[i][j] != z[j][i] for i in range(n) for j in range(i)):
        return False
    for k in range(n):
        pivot = z[k][k]
        if pivot < 0:
            return False
        if not pivot:
            if any(z[i][k] for i in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            if z[i][k]:
                u = F(z[i][k], pivot)
                for j in range(i, n):
                    z[j][i] -= u * z[j][k]
                    z[i][j] = z[j][i]
    return True


def positive(row):
    n = len(row)
    return psd([[row[(j - i) % n] for j in range(n)] for i in range(n)])


def poly_filter(R, cap):
    # Coefficients in ascending powers of the eigenvalue.
    prev, cur = (ONE,), (ONE, -F(2, cap))
    terms = [prev, cur]
    for _ in range(2, R + 1):
        nxt = [ZERO] * (len(cur) + 1)
        for j, x in enumerate(cur):
            nxt[j] += 2 * x
            nxt[j + 1] -= F(4, cap) * x
        for j, x in enumerate(prev):
            nxt[j] -= x
        prev, cur = cur, tuple(nxt)
        terms.append(cur)
    h = [ONE] + [ZERO] * R
    for row in terms[1:]:
        for j, x in enumerate(row):
            h[j] += 2 * x
    h = scale(F(1, 2 * R + 1), h)
    check(h[0] == 1 and len(h) == R + 1, "Dirichlet normalization")
    return h, scale(-ONE, h[1:])


def poly_circ(poly, row):
    n = len(row)
    vector = (ZERO,) * n
    for value in reversed(poly):
        vector = add(circ(row, vector), scale(value, unit(n)))
    return vector


def filter_equation(p, h, g):
    check(add(h, circ(p, g)) == unit(len(p)), "residual identity")


def gram_case(k):
    # The k-intervals on a cycle, and the k sets omitting one of k+1 points.
    total = 0
    r = k - 1
    ell = k * r
    for n in (k + 1, 2 * k + 1):
        edges = tuple(frozenset((i + j) % n for j in range(k)) for i in range(n))
        e = unit(n)
        gram = tuple(F(sum(0 in f and j in f for f in edges), k) for j in range(n))
        check(all(sum(i in f for f in edges) == k for i in range(n)), "cyclic degrees")
        N = add(gram, scale(-1, e))
        N2 = circ(N, N)
        A = scale(F(1, r), add(scale(r - 1, N), circ(N, N2)))
        P = add(e, A)
        factored = circ(gram, scale(F(1, r), add(N2, scale(-1, N), scale(r, e))))
        check(P == factored and sum(P) == ell and min(A) >= 0, "star Gram factorization")
        check(positive(gram) and positive(P), "Gram positivity")
        check(positive(add(P, scale(F(1, 4 * r) - 1, gram))), "Gram domination")
        check(positive(add(scale(ell, e), scale(-1, P))), "spectral cap")
        # Direct rooted counting by flag positions, independently of the polynomial.
        root = [0] * n
        for edge in edges:
            if 0 not in edge:
                continue
            for v in edge - {0}:
                for y in edge - {0, v}:
                    root[y] += k * k
                for center in edges:
                    if v not in center:
                        continue
                    for b in center - {v}:
                        for arm in edges:
                            if b in arm:
                                for y in arm - {b}:
                                    root[y] += 1
        check(scale(F(1, r * k ** 3), root) == A, "rooted counting row")
        for R in (1, 2, 5, 8):
            hpoly, gpoly = poly_filter(R, ell)
            h, g = poly_circ(hpoly, P), poly_circ(gpoly, P)
            filter_equation(P, h, g)
            check(positive(add(scale(F(ell, (2 * R + 1) ** 2), e),
                               scale(-1, circ(P, circ(h, h))))), "filtered PSD")
            for row, bound in ((h, 1), (g, R ** 2)):
                check(positive(add(scale(bound * bound, e), scale(-1, circ(row, row)))),
                      "polynomial spectral norm")
                action = circ(A, row)
                check(sum(x * x for x in action) <= bound * bound * sum(x * x for x in A),
                      "filtered row norm")
                check(max(map(abs, action)) <= R * R * (max(A) + 10 * sum(x * x for x in A)),
                      "filtered entries")
            total += 1
    return total



def path(k, t, base=0):
    # Build a linear configuration and label every vertex.
    centers = tuple(frozenset(range(base + i * k, base + (i + 1) * k)) for i in range(t))
    unused = [sorted(c) for c in centers]
    attachments = []
    for i in range(t - 1):
        attachments.append((unused[i].pop(), unused[i + 1].pop()))
    attachments.extend((v,) for points in unused for v in points)
    new = []
    j = base + t * k
    for coords in attachments:
        fresh = range(j, j + k - len(coords))
        new.append(frozenset(tuple(coords) + tuple(fresh)))
        j += k - len(coords)
    return centers, tuple(new)


def matching(edges):
    used = set()
    for e in edges:
        if not e or used.intersection(e):
            return False
        used.update(e)
    return True


def switch(k, old, new):
    check(all(len(e) == k for e in old + new), "uniformity")
    check(matching(old) and matching(new), "disjointness")
    before, after = set().union(*old), set().union(*new)
    check(before <= after, "old coverage")
    leaves = after - before
    geometry(k, len(old), len(new), len(leaves))
    adj = defaultdict(set)
    for i, f in enumerate(old):
        for j, g in enumerate(new):
            check(len(f & g) <= 1, "single incidence")
            if f & g:
                adj[i].add(len(old) + j)
                adj[len(old) + j].add(i)
    for j in range(len(new)):
        check(1 <= len(adj[len(old) + j]) <= 2, "connector arity")
    reached = {0}
    for _ in range(len(old) + len(new)):
        reached |= set().union(*(adj[x] for x in reached))
    check(len(reached) == len(old) + len(new), "connected incidence tree")
    for p in (1, 2, 3):
        def value(S):
            return sum((v - 7) ** p for v in S)
        check(value(leaves) == sum(map(value, new)) - sum(map(value, old)), "whole-edge identity")
    return frozenset(leaves)


def path_masks(k, t):
    # Exhaust the sets of inserted edges pinning zero, one or >=2 leaves
    # on the shortest examples. Count maximal loads within each type.
    old, new = path(k, t)
    leaf = switch(k, old, new)
    m = len(new)
    r = k - 1
    sizes = [len(e & leaf) for e in new]
    count = 0
    for pattern in product(range(3), repeat=m):
        if any(a > b for a, b in zip(pattern, sizes)):
            continue
        j = sum(v if z == 2 else z for v, z in zip(sizes, pattern))
        if j < 2:
            continue
        chosen = [i for i, z in enumerate(pattern) if z == 2]
        singles = pattern.count(1)
        if not chosen:
            cost = j - 1
        else:
            fixed = sorted(i for i, c in enumerate(old) if any(c & new[b] for b in chosen))
            gaps = 0
            for i, h in zip(fixed, fixed[1:]):
                if h == i + 1 and pattern[i] == 2:
                    continue
                if all(pattern[v] == 0 for v in range(i, h)):
                    gaps += 1
            cost = len(chosen) + singles + gaps
        required = (j + 1) // 2 if k == 3 else max(ONE, F(m * (j - 1), len(leaf) - 1))
        check(cost >= required, "specified leaf count")
        count += 1
    return count


def switches():
    total = 0
    for k in RANKS:
        for t in (1, 2, 3, 6, 10):
            old, new = path(k, t)
            a, b = path(k, t, 100000)
            l1, l2 = switch(k, old, new), switch(k, a, b)
            extra = (frozenset(range(-k, 0)),)
            check(l1.isdisjoint(l2) and matching(old + a + extra) and matching(new + b + extra),
                  "simultaneous paths")
        total += path_masks(k, 1)
    for k, t in ((4, 2), (4, 3), (5, 2)):
        total += path_masks(k, t)
    return total


def affine(k, prime):
    return tuple(frozenset(i * prime + (a + i * u) % prime for i in range(k))
                 for u in range(prime) for a in range(prime))


def pad(k, D, b, modulus=None):
    if modulus is None:
        modulus = factorial(k) * D + 1
    # In the full template the part differences must be units. For the
    # checks it suffices to enumerate each difference of slopes once.
    for di in range(1, k):
        check(len({di * u % modulus for u in range(b)}) == b, "unique padding slope")
    if modulus > 500:
        return
    edges = tuple(frozenset((i, (j + i * u) % modulus) for i in range(k))
                  for j in range(modulus) for u in range(b))
    degree = Counter(v for e in edges for v in e)
    check(len(degree) == k * modulus and set(degree.values()) == {b}, "regular padding")
    pairs = Counter(p for e in edges for p in combinations(sorted(e), 2))
    check(max(pairs.values()) == 1, "linear padding")


def near_regular():
    count = 0
    for k in RANKS:
        p = 11
        edges = affine(k, p)
        pairs = Counter(pair for edge in edges for pair in combinations(sorted(edge), 2))
        check(max(pairs.values()) == 1, "affine linear")
        for b in (0, 1, 3, 8):
            H = tuple(e for e in edges if not (e & set(range(b))))
            deg = Counter(v for e in H for v in e)
            check(len(deg) == k * p - b, "parts")
            check(all(deg[v] == (p if v < p else p - b) for v in deg), "deficiency profile")
            trial = H[:p - b]
            check(matching(trial) and len(deg) - k * len(trial) == (k - 1) * b,
                  "attaining the part obstruction")
            count += 1
        for D in (2, 3, 5):
            pad(k, D, D)
    return count


def layer_law(edges, weights, theta):
    # Integrate the isolation coins only on marked isolated labels.
    neighbors = [{j for j, f in enumerate(edges) if j != i and f & e}
                 for i, e in enumerate(edges)]
    mark = tuple(2 * theta * w for w in weights)
    check(len(edges) == len(weights) and all(0 <= p <= 1 for p in mark), "mark law")
    thin = []
    for adj in neighbors:
        survival = ONE
        for j in adj:
            survival *= 1 - mark[j]
        check(survival >= F(1, 2), "legal thinning")
        thin.append(F(1, 2) * survival ** (-1))
    law = defaultdict(F)
    for bits in product(range(2), repeat=len(edges)):
        mset = {i for i, flag in enumerate(bits) if flag}
        probability = ONE
        for i, prob in enumerate(mark):
            probability *= prob if bits[i] else (1 - prob)
        isolated = sorted(i for i in mset if not (neighbors[i] & mset))
        for flags in product(range(2), repeat=len(isolated)):
            out = frozenset(i for i, b in zip(isolated, flags) if b)
            mass = probability
            for i in isolated:
                mass *= thin[i] if i in out else (1 - thin[i])
            law[out] += mass
    check(sum(law.values()) == 1 and all(matching([edges[i] for i in o]) for o in law),
          "layer law")
    for i, w in enumerate(weights):
        check(sum(p for o, p in law.items() if i in o) == theta * w, "exact marginals")
    return law


def matvec(matrix, vector):
    return tuple(sum(a * b for a, b in zip(row, vector)) for row in matrix)


def action(poly, matrix, vector):
    ans = (ZERO,) * len(matrix)
    for coeff in reversed(poly):
        ans = add(matvec(matrix, ans), scale(coeff, vector))
    return ans


def degree_law(bad=False):
    # Two labels on one ordinary 6-set and separate center flags.
    pts = tuple(range(6))
    ordinary = frozenset(pts)
    edges = (ordinary | {6}, ordinary | {7}) + tuple(frozenset([i]) for i in range(8))
    weights = (F(1, 4), F(1, 4)) + (F(1, 2),) * 6 + (F(1, 8),) * 2
    theta = F(1, 56)
    q = 1 - theta
    Q = 1 - theta * F(3, 8)
    law = layer_law(edges, weights, theta)
    trials = [(set(range(8)) - set().union(*(edges[i] for i in o)), p)
              for o, p in law.items() if p]
    for x in range(8):
        check(sum(p for free, p in trials if x in free) == (q if x < 6 else Q), "survival")
    denom = tuple(sum(p for free, p in trials if e <= free) for e in edges)
    check(denom[0] != q ** 6 * Q, "dependent flags witness")
    if bad:
        denom = (q ** 6 * Q,) + denom[1:]
    parts = tuple(e & ordinary for e in edges)
    P = tuple(tuple(sum(w for w, E in zip(weights, parts) if i in E and j in E)
                    for j in pts) for i in pts)
    check(psd(P) and all(P[i][i] == 1 for i in pts), "supplemented Gram")
    hp, gp = poly_filter(3, 6)
    mean = (ZERO,) * len(pts)
    active = 0
    for free, prob in trials:
        l = tuple(q * w * den ** (-1) if (e - ordinary) <= free else ZERO
                  for w, e, den in zip(weights, edges, denom))
        rows = tuple(tuple(sum(v for v, E in zip(l, parts)
                               if x in E and y in E and E - {x} <= free)
                           for y in pts) for x in pts)
        errors = tuple(rows[x][x] - 1 for x in pts)
        d = tuple(errors[i] if i in free else ZERO for i in pts)
        mean = add(mean, scale(prob, d))
        rhs = scale(q ** (-1), add(matvec(P, d), scale(-1, d)))
        z = action(gp, P, rhs)
        check(add(matvec(P, z), action(hp, P, rhs)) == rhs, "polynomial cancellation")
        u = add(errors, scale(-1, z))
        for x in pts:
            if x not in free:
                continue
            actual = sum(v * (1 - sum(u[y] for y in E)) for v, E in zip(l, parts)
                         if x in E and E <= free) - 1
            expansion = z[x] - errors[x] * u[x] - sum(rows[x][y] * u[y] for y in pts if x != y)
            check(actual == expansion, "corrected degree identity")
            active += int(actual != errors[x])
    check(all(x == 0 for x in mean), "joint centering")
    check(active > 0, "nontrivial correction")
    return len(trials), active



def colors_ok(edges, lists, colors):
    check(len(colors) == len(edges) == len(lists), "full assignments")
    check(all(c in allowed for c, allowed in zip(colors, lists)), "list membership")
    placements = [frozenset((v, c) for v in e) for e, c in zip(edges, colors)]
    check(matching(placements), "slot collisions")
    check(all(colors[i] != colors[j] or not (edges[i] & edges[j])
              for i, j in combinations(range(len(edges)), 2)), "edge conflicts")


def color_count(edges, lists):
    seen = set()
    colors = []

    def traverse(i):
        if i == len(edges):
            colors_ok(edges, lists, colors)
            return 1
        total = 0
        for c in lists[i]:
            slots = {(x, c) for x in edges[i]}
            if slots.isdisjoint(seen):
                colors.append(c)
                seen.update(slots)
                total += traverse(i + 1)
                seen.difference_update(slots)
                colors.pop()
        return total
    return traverse(0)


def max_matching(edges):
    def solve(i, used):
        if i == len(edges):
            return 0
        ans = solve(i + 1, used)
        if not used & edges[i]:
            ans = max(ans, 1 + solve(i + 1, used | edges[i]))
        return ans
    return solve(0, frozenset())


def finish_case(r, defect=""):
    # Two real switches and a third request discharged by a padding edge.
    edges, allowed, pre, shifts = [], [], {}, []
    reserved = set()
    for z in range(3):
        x = z * 5 * r
        a = len(edges)
        edges.append(frozenset(range(x, x + r)))
        allowed.append((0, z + 5))
        Y = frozenset((v, 0) for v in edges[a] if v != x)
        reserved.update(Y)
        if z < 2:
            f = len(edges)
            edges.append(frozenset([x] + list(range(x + r, x + 2 * r - 1))))
            allowed.append((0, 1, 2))
            pre[f] = 0
            reserved.update((v, 1) for v in edges[f])
            shifts.append((a, Y, (x, 0), f, 1))
        else:
            shifts.append((a, Y, (x, 0), None, None))
    if defect == "double":
        a, Y, x, f, c = shifts[1]
        shifts[1] = (a, Y, x, shifts[0][3], c)
    if defect == "missing":
        reserved.remove(next(iter(shifts[0][1])))
    if defect == "reserved_last":
        reserved.add(shifts[0][2])
    if defect == "donor":
        reserved.remove((0, 1))
    if defect == "wrong_color":
        allowed[1] = (0, 2)
    if defect == "no_hole":
        pre[0] = 5
    keys = set()
    result = dict(pre)
    for a, Y, x, f, c in shifts:
        check(a not in pre and a not in result, "hole")
        check(Y <= reserved and x not in reserved and len(Y) == r - 1, "request reserve")
        check(Y | {x} == frozenset((v, 0) for v in edges[a]), "request assignment")
        key = ("pad", x) if f is None else ("job", f)
        check(key not in keys, "single use of a protected edge")
        keys.add(key)
        if f is not None:
            check(f in pre and x in {(v, pre[f]) for v in edges[f]}, "free last slot")
            moved = {(v, c) for v in edges[f]}
            check(moved <= reserved and moved.isdisjoint(Y), "reserved donor")
            result[f] = c
        result[a] = 0
    colors_ok(edges, allowed, tuple(result[i] for i in range(len(edges))))


def finite_lists():
    fano = tuple(frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in range(7))
    check(max_matching(fano) == 1 and max_matching(affine(3, 3)) == 3, "exact matching sizes")
    check(color_count(fano, [range(6)] * 7) == 0, "six colors fail")
    check(color_count(fano, [range(7)] * 7) == factorial(7), "seven colors suffice")
    disjoint = (frozenset((0, 1, 2)), frozenset((3, 4, 5)))
    triangle = (frozenset((0, 1, 2)), frozenset((2, 3, 4)), frozenset((4, 5, 0)))
    repeated = (frozenset((0, 1, 2)), frozenset((0, 1, 2)), frozenset((0, 4, 5)))
    total = 0
    for edges in (disjoint, triangle, repeated):
        for lists in product(tuple(combinations(range(4), 2)), repeat=len(edges)):
            direct = sum(all(c[i] != c[j] or not edges[i] & edges[j]
                             for i, j in combinations(range(len(c)), 2))
                         for c in product(*lists))
            check(color_count(edges, lists) == direct, "auxiliary matching equivalence")
            total += 1
    for k in RANKS:
        finish_case(k - 1)
    return total + 2


def neg_controls():
    ran = []

    def reject(name, fn):
        try:
            fn()
        except FailedCheck:
            ran.append(name)
            return
        raise FailedCheck("undetected mutation " + name)

    reject("radius versus tails", lambda: triple_limits(m=F(35, 1000)))
    reject("incorrect filter scale", lambda: triple_limits(rad=F(20, 1000)))
    reject("too many pins charged as two arms", lambda: triple_limits(powers=(1, 2, 2, 3, 2)))
    reject("interpolating p lambda", lambda: triple_limits(separate=False))
    reject("boundary with no slack", lambda: larger_limits(4, 1, F(4, 11)))
    reject("insufficient centers", lambda: larger_limits(4, 2, F(3, 8)))
    reject("overlarge codegree", lambda: reserve_limits(3, F(37, 100), F(36, 100), F(1, 10)))
    reject("no surplus gap", lambda: reserve_limits(3, F(36, 100), F(36, 100), F(1, 100)))
    reject("nondilute whole reserve", lambda: reserve_limits(3, F(37, 100), F(1, 3), F(1, 100)))
    reject("wrong number of leaves", lambda: geometry(4, 2, 7, 19))
    reject("growing path tail too weak", lambda: log_budget(moment=2))
    reject("critical three-leaf level", lambda: log_budget(match=170))
    reject("endgame logarithmic margin", lambda: log_budget(surplus=258))
    reject("oversized center loss", lambda: log_budget(pair=26))
    reject("negative mark probability", lambda: layer_law(({1},), (-1,), F(1, 8)))
    reject("nonunit part difference", lambda: pad(4, 4, 4, 6))
    reject("product in place of joint probability", lambda: degree_law(True))
    reject("negative Gram direction", lambda: check(positive((1, 2, 2)), "PSD"))
    reject("zero diagonal with nonzero row", lambda: check(psd([[0, 1], [1, 1]]), "PSD"))
    reject("defective inverse", lambda: filter_equation(unit(3), unit(3), unit(3)))
    old, new = path(4, 2)
    corrupt = (new[0] - {max(new[0])}) | {max(new[1])}
    reject("colliding leaves", lambda: switch(4, old, (corrupt,) + new[1:]))
    reject("lost center point", lambda: switch(4, old, new[:-1]))
    reject("nonuniform arm", lambda: switch(4, old, (new[0] - {max(new[0])},) + new[1:]))
    reject("shared center", lambda: switch(4, old + old, new))
    for fault in ("double", "missing", "reserved_last", "donor", "wrong_color", "no_hole"):
        reject("finish " + fault, lambda: finish_case(3, fault))
    reject("two edges use one color slot", lambda:
           colors_ok(({0, 1, 2}, {0, 3, 4}), ((0, 1), (0, 1)), (0, 0)))
    check(len(set(ran)) == len(ran) >= 12, "distinct semantic mutations")
    return len(ran)


def main():
    syntax = syntax_counts()
    check(syntax == (0, 0, 0, 0), "AST")
    print("AST " + "/".join(str(n) for n in syntax))
    print("ranks " + " ".join(str(k) for k in RANKS))
    print("pin endpoint comparisons", exponents())
    print("mixed center and leaf levels", mixed_pins())
    print("cyclic Gram/filter cases", sum(gram_case(k) for k in RANKS))
    print("path pin patterns", switches())
    print("affine deficiency cases", near_regular())
    trials, active = degree_law()
    print("selection outcomes", trials, "nontrivial corrected rows", active)
    print("finite list instances", finite_lists())
    print("semantic negative controls", neg_controls())
    print("PASS")


if __name__ == "__main__":
    main()

