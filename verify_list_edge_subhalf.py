#!/usr/bin/env python3
"""Exact arithmetic and finite tests for the manuscript, Python 3.9 or newer.

Power comparisons are monotone certificates in X. No large graph or
threshold from the theorem is allocated. The manuscript proves the
probabilistic estimates and general combinatorial implications analytically.
"""
import argparse
import ast
import json
from fractions import Fraction as F
from itertools import combinations, product


class Rejected(ValueError):
    """A specific hypothesis or conclusion failed."""


def require(truth, label):
    if not truth:
        raise Rejected(label)


def must_reject(label, function, *args):
    try:
        function(*args)
    except Rejected as failure:
        require(failure.args == (label,), "wrong rejection")
        return
    raise Rejected("negative control unexpectedly accepted")


def syntax():
    with open(__file__, "r", encoding="utf-8") as source:
        tree = ast.parse(source.read(), feature_version=(3, 9))
    banned = {"float", "eval", "exec", "compile", "__import__", "round"}
    modules = {"argparse", "ast", "json", "fractions", "itertools"}
    counts = [0, 0, 0, 0]
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            counts[0] += type(node.value).__name__ in {"float", "complex"}
        if isinstance(node, ast.Div):
            counts[1] += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            counts[2] += node.func.id in banned
        if isinstance(node, ast.Import):
            counts[3] += sum(item.name not in modules for item in node.names)
        if isinstance(node, ast.ImportFrom):
            counts[3] += node.module not in modules
        require(not isinstance(node, ast.Assert), "disabled checks")
    require(not any(counts), "AST")
    return counts


def dominates(label, power, terms, coefficient=1):
    """Prove sum c X^a < coefficient X^power for X >= 2^1000000.

    Cap savings at 512 bits to keep all integers small. Powers may
    be rational. Round each exponent saving down to whole bits.
    """
    total = F(0)
    for c, a in terms:
        gap = F(power) - a
        require(c >= 0 and gap >= 0, label)
        bits = min(512, (gap.numerator * 1000000) // gap.denominator)
        total += F(c) * F(1, 1 << bits)
    require(total < coefficient, label)


def layer_constants():
    # Use nested logarithms to bound the constants in Section 1.
    # The base of B is at least two, K < 2^klog. Thus
    # 2^(2^40) beats 4 times log2 of the layer error.
    layers = 1 << 16
    klog = 4 + 2 * (layers + 1)
    require(klog + 1 + 6 + 18 + 2 < (1 << 40), "layer constants")
    require(10 * (layers + 1) * 7 < (1 << 40), "resampling constants")
    require(16 ** 20 <= 2 ** 100 and 100 * 2 ** 100 < 2 ** 200,
            "constant budget")
    require((1 << 40) > 1000000, "threshold")
    rho = F(1, 20)
    theta = F(1, 100)
    for rate, rank in ((rho, 3), (theta, 7)):
        require(1 - 2 * rate * rank >= F(1, 2), "isolation")
        require(4 * rate * rank * rank <= 20, "common blockers")
    require(1 + 2 * rho * layers >= 32 ** 2, "layers suffice")
    require((1 - rho) * F(1, 32) > F(1, 34), "q lower")
    require(F(1, 32) + F(1, 10000) < F(1, 30), "q upper")
    require(1 - rho - F(1, 30) > F(9, 10), "center density")
    # Enclose every iterate, rounding outwards after the cubic.
    # The update has derivative at least 1-3 rho > 0 on [0,1].
    require(3 * rho < 1, "cubic monotonicity")
    scale = 1 << 100
    low = high = scale
    denominator = 20 * scale * scale
    for i in range(1, layers + 1):
        require(32 * low > scale, "first crossing")
        old_low, old_high = low, high
        low -= (low ** 3 + denominator - 1) // denominator
        high -= high ** 3 // denominator
        require(0 < low <= high <= old_high and low <= old_low,
                "center recurrence")
        if 32 * high <= scale:
            break
    require(32 * high <= scale < 34 * low, "center stop")
    return i


def scales(moment=72, radius=60, stop=50010, transition=100):
    n = 100000
    reserve = 49999
    tail = F(moment, 2)
    slack = F(1, 100)
    require(F(reserve, n) < F(1, 2) and reserve > 0, "sub-half")
    require(radius > 0 and moment > 0, "positive scales")
    # log D < X^(1/10) / 10^6, using integral for log X.
    dominates("log", F(1, 10), [(20 * n * 10 ** 6, F(1, 20))])
    dominates("coordinate maxima", moment, [(200, F(1, 10))])
    dominates("local lemma", moment,
              [(2000, radius + F(1, 10)), (40, 0)])
    require(11 < 2 ** n and radius >= 1, "ball count")
    require(200 * 2 + 100 <= 1000, "dependency powers")
    dominates("layer radius", radius, [(10 * (2 ** 16 + 1), 0)])
    dominates("time horizon", 1, [(100 * stop, F(1, 10)), (1, 0)])
    # Entropy bounds 2 t^2 C b^2 <= 1 and quadratic-to-linear split.
    require(6 * 20 ** 2 > 12 ** 2 and 20 ** 2 > 8, "entropy tail")
    require(F(7, 8) == (F(1, 2) ** 2 - F(1, 2) + 2) * F(1, 2),
            "projection energy")
    # sqrt(lambda)*p <= X^-49999 from (33)
    code = (1, 2, 2, 3, 3)
    dominates("Young diagonal", -4, [(10, -5 + slack), (10, -800)])
    dominates("Young off diagonal", transition, [(50, moment + 5 + 2 * slack)])
    dominates("paths in recurrence", 110, [(1, transition + 1)])
    dominates("sum constant", 2, [(15, 1 + slack)])
    require(F(99, 100) > F(1, 2), "last round floor")
    for j, exponent in enumerate(code, 2):
        # A single affine exponent in -log_X(p) is maximal at one
        # of the two endpoints. This covers all p_i, without sampling.
        for loss in (0, stop + 1):
            x = 2 + 110 * (j - 2) - n * exponent + (j - 1) * loss
            require(x <= -48000, "pin envelope")
            require(x - 2 * loss <= -99998, "pair envelope")
    dominates("potential", -1000, [(8, slack + moment + 2 * radius - 24000)])
    dominates("filtered error", -50018,
              [(2, slack + tail - radius - 49999),
               (64, slack + 2 * moment + 4 * radius - 73999)])
    # (29), (30), (34). Bounds are invariant under one step.
    q = F(99, 100)
    require(q * (1 + F(1, 10000)) < F(991, 1000), "deficiency factor")
    require(4 < 500 and F(991, 1000) * 500 + 2 * q < 500,
            "deficiency induction")
    dominates("deficiency", -7, [(500 * F(100, 99), -50018 + stop)])
    require(F(1, 30) * F(5, 9) * 2 < F(1, 16), "initial center")
    dominates("center product", 0, [(F(1, 4), 0), (1, 1 - 40000)], F(1, 3))
    require(F(3, 2) * 2 * F(1, 16) < F(1, 4), "center geometric term")
    dominates("center floor", -40000, [(3, 1 + transition - 48000)])
    dominates("center moments", -1000, [(2, moment - 24000 + slack)])
    dominates("set deviation", 90, [(2, tail + 50 + slack)])
    dominates("singleton deviation", 200, [(16, 100 + moment)])
    require(25 * q * q > 20, "normalized count")
    dominates("set induction", -2, [(5, 90 - F(n - stop - 1, 2))])
    require(4 * 500 * 20 == 40000, "waste multiplier")
    dominates("uncovered", 49992,
              [(20, n - stop), (40000, 1 + n - 50018), (1, 201)])
    # Sampling items and the last local lemma.
    dominates("list trimming", n, [(16, reserve), (1, 0)], F(1, 4))
    require(8 < 16 and F(5, 4) * 2 < 3, "reserve means")
    dominates("weighted tails", reserve - slack,
              [(512 * 120, F(1, 10)), (512, 0)])
    dominates("small binomial tail", 1, [(120, F(1, 10))])
    dominates("bipartition", 2 * reserve - 1, [(1600, reserve)])
    dominates("reserve LLL", 100, [(16 * 5 ** 8, 8)])
    require(3 * 200 * 3 == 1800, "useful multiplicity")
    candidate = 3 * reserve - 1 - n
    dominates("retained options", candidate, [(72000, 49995)])
    dominates("first layer deviation", candidate,
              [(10 ** 9, moment + 2 * slack)])
    dominates("secondary expectation", n, [(64, 2 * reserve)])
    dominates("secondary tail", 100, [(2, moment)])
    dominates("reserve load", n, [(1, n), (192, 2 * reserve)], 10)
    dominates("triple load", n, [(24, reserve)], 10)
    # Divide the atomic-event LLL by K >= X^49995 / 2.
    dominates("final LLL", 49995, [(64, 49992), (8, 0)])
    return F(reserve, n)


def scalar_checks():
    """Supporting inequalities with one fixed-factor budget X^(1/100)."""
    c = F(1, 100)
    dominates("center thinning margin", 0, [(1, c - 100000)], F(1, 10000))
    dominates("six point conditioning", 0, [(40 ** 7, c - 48000)], F(1, 2))
    dominates("pair interaction", 0, [(1000, 3 * c - 100000)], F(1, 2))
    # Rank and coefficient factors in (5) and (6).
    require(49 * 4 * F(1, 20) < 20 and 20 * 2 < 100, "log blockers")
    require(100 + 8 + 1 <= 1000 and 1000 + 7 <= 10 ** 5,
            "disjoint expansion")
    # (1) and (4). The moment iteration costs a geometric sum.
    # 2 <= e < 3, 1/2 < log(2) < 3/4 in the two chord bounds.
    require(2 < 4 and F(1, 2) * (1 - F(3, 4)) >= F(1, 8),
            "moment and lower tail")
    require(2 * 2 + 2 == 6 and 20 ** 2 >= 4 * 6 and 20 ** 2 >= 4 * 2,
            "entropy optimizer")
    # Divided differences and cancellation at a small eigenvalue.
    # For s >= 1/2 the estimates on |h'| and |1-h| give
    # |g'| <= 2 R^2 + 8 <= 10 R^2.
    require(2 + 8 <= 10 and 2 * 2 <= 10, "divided difference")
    require(1 + (2 + 2 ** 3) * F(1, 2) == 6, "spectral end")
    dominates("quadratic drift", -50018,
              [(2, 72 + 2 * 60 - 73999 + c),
               (4, 36 + 2 * 60 - 73999 + c)])
    dominates("provisional singleton", -50018, [(2, c - 100000)])
    dominates("option multiplier", -800,
              [(12, -1000), (20, c - 48000), (4, -900)])
    dominates("initial arm product", -800,
              [(12 * 40 ** 2, -1000), (4, -900)])
    require(2 * F(99, 100) ** 7 > 1, "retention denominators")
    # (30) expansion via paths in the upper triangular recurrence.
    # Sum of nonconstant binomial terms <= u/(1-u) <= 2u, u=X^-3.
    dominates("product of small losses", 0, [(1, -3)], F(1, 2))
    for jumps in range(5):
        dominates("pin path", 1 + 110 * jumps,
                  [(3, c + 101 * jumps)])
    dominates("reserve tails", 0, [(6, -2)], F(1, 4))
    dominates("second-pair tails", 0, [(192, -2)], F(1, 4))
    require(2 * F(1, 100) < 4 * F(1, 2), "dummy mark upper tail")
    require(8 * F(1, 2) - 3 >= 1 and 8 * F(1, 2) - 1 >= 3,
            "reserve sum upper tail")
    require(4 * 8 == 32 and 8 * 8 * 8 == 512 and 16 < 100,
            "crossing tails")
    # Base variable here is D: 2 D^2 + 2 < D^20, so (2 D^2 + 2) D^-120 < D^-100.
    dominates("cut union bound", 20, [(2, 2), (2, 0)])
    dominates("incident padding", 2 * 49999 - 1, [(1600, 49999)])
    dominates("padding supply", 100000, [(F(2, 200), 2 * 49999 - 1)])
    dominates("atomic choices", 49995, [(2, 0)])
    # If sqrt(m h/D) + m is multiplied by the budget, this is
    # less than h/(40 D) when h/D >= X^49996 / 1800.
    dominates("useful count", 49996, [(1800 * 100 ** 2 * 2, 72 + 2 * c)])
    require(F(1, 100) + F(1, 10000) < F(1, 40), "protected deviation")
    # Atomic event degree is bounded by 8 K X^49992, including
    # possible overlaps of the two variables' neighborhoods.
    require(2 * (1 + 1 + 2) == 8, "resource incidence")


def projection_coefficients(degree):
    # Exact polynomials in u=cos(phi), including evaluation at u=1
    # by coefficient comparison. Check the Dirichlet identity
    # (1-u) (1+2 sum T_j)^2 = 1-T_(2R+1).
    def add(*terms):
        out = [0] * max(len(p) for p in terms)
        for poly in terms:
            for k, a in enumerate(poly):
                out[k] += a
        while len(out) > 1 and not out[-1]:
            out.pop()
        return out

    def times(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out

    polys = [[1], [0, 1]]
    for _ in range(2 * degree):
        polys.append(add(times([0, 2], polys[-1]), times([-1], polys[-2])))
    d = add([1], *[times([2], p) for p in polys[1:degree + 1]])
    require(sum(d) == 2 * degree + 1, "filter normalization")
    require(times([1, -1], times(d, d)) ==
            add([1], times([-1], polys[2 * degree + 1])), "filter identity")
    require(2 * sum(j * j for j in range(degree + 1)) <=
            3 * (2 * degree + 1) * degree ** 2, "filter derivative")


def bottlenecks():
    # Exact finite versions of the independent heuristics and of
    # the nonzero covariance for the conditional triangle experiment.
    for a in (2, 3, 5, 19):
        for b in (4, 5, 6):
            d = a ** 10
            p = F(a ** b, d)
            mean = d * p ** 2
            variance = mean * (1 - p ** 2)
            require(0 < variance < mean, "variance")
            require((mean == 1) == (b == 5), "direct scale")
            require((d ** 3 * p ** 5 == 1) == (b == 4), "star scale")
            require(d ** 3 * p ** 5 == d * p * mean ** 2, "root count")
    for size in (3, 4, 7, 11):
        outcomes = [(i == 1 and i != j, j == 1 and i != j)
                    for i, j in product(range(1, size), repeat=2)]
        mean = F(sum(a for a, b in outcomes), len(outcomes))
        cov = F(sum(a and b for a, b in outcomes), len(outcomes)) - mean ** 2
        require(cov == -F(size - 2, (size - 1) ** 2) ** 2, "triangle")
    # Exact noiseless Molloy--Reed gap identity.
    for length in range(3, 18):
        for supply in range((length + 1) // 2, length + 1):
            retain = F(length - 1, length) ** (2 * supply - 2)
            keep = 1 - F(supply, length) * retain
            require(length * keep ** 2 - supply * keep * (1 - retain)
                    == keep * (length - supply), "gap transport")



def disjoint(edges):
    whole = set()
    for edge in edges:
        if len(set(edge)) != len(edge) or not whole.isdisjoint(edge):
            return False
        whole.update(edge)
    return True


def layer_distribution(edges, weights, rate):
    """Enumerate raw marks, then the conditional isolation coins."""
    indices = tuple(range(len(edges)))
    adjacent = [tuple(j for j in indices if i != j and
                      not set(edges[i]).isdisjoint(edges[j])) for i in indices]
    raw = [2 * rate * w for w in weights]
    require(all(0 <= p <= 1 for p in raw), "raw probability")
    coins = []
    for hood in adjacent:
        prob = F(1)
        for j in hood:
            prob *= 1 - raw[j]
        require(prob >= F(1, 2), "valid equalization")
        coins.append(F(1, 2) * F(prob.denominator, prob.numerator))
    events = {}
    for marks in product((False, True), repeat=len(edges)):
        mass = F(1)
        for hit, p in zip(marks, raw):
            mass *= p if hit else 1 - p
        isolated = [i for i in indices if marks[i] and
                    not any(marks[j] for j in adjacent[i])]
        for bits in product((False, True), repeat=len(isolated)):
            out = tuple(i for i, kept in zip(isolated, bits) if kept)
            prob = mass
            for i, kept in zip(isolated, bits):
                prob *= coins[i] if kept else 1 - coins[i]
            events[out] = events.get(out, 0) + prob
    require(all(p >= 0 for p in events.values()), "negative mass")
    require(sum(events.values()) == 1, "layer mass")
    for out in events:
        require(disjoint(edges[j] for j in out), "layer matching")
    for i, w in enumerate(weights):
        require(sum(mass for out, mass in events.items() if i in out)
                == rate * w, "layer marginal")
    return events


def test_selection():
    # Two overlapping stars, one center conflict, a disjoint star,
    # and singleton supplementation on two vertices.
    ordinary = [tuple(range(6)), (0, 6, 7, 8, 9, 10),
                tuple(range(11, 17)), tuple(range(17, 23)), (1,), (22,)]
    centers = (30, 31, 30, 32, None, None)
    edges = [e + ((c,) if c is not None else ())
             for e, c in zip(ordinary, centers)]
    weights = (F(1, 4), F(1, 3), F(1, 6), F(1, 4), F(3, 4), F(3, 4))
    theta = F(1, 100)
    law = layer_distribution(edges, weights, theta)
    vertices = range(23)
    survival = [1 - theta * sum(w for e, w in zip(ordinary, weights) if x in e)
                for x in vertices]
    live = {out: set(vertices).union({30, 31, 32}).difference(
        *(set(edges[i]) for i in out)) for out in law}
    for x in vertices:
        require(sum(law[out] for out in law if x in live[out]) == survival[x],
                "survival marginal")
    # Check inverse probability weighting for all options, including
    # outcomes where different arms depend on the very same mark.
    target = F(99, 100)
    prospective = []
    for e, w in zip(edges, weights):
        p = sum(law[out] for out in law if set(e) <= live[out])
        prospective.append(w * target * F(p.denominator, p.numerator))
    expectation = [F(0)] * len(ordinary)
    for out, mass in law.items():
        for i, e in enumerate(edges):
            if set(e) <= live[out]:
                expectation[i] += mass * prospective[i]
    require(expectation == [target * w for w in weights], "centering")
    # Also test a completely supplemented selection experiment: every
    # ordinary vertex has weighted degree 1 and the center has degree b0=1/2.
    full_ord = [tuple(range(6))] + [(x,) for x in range(6)]
    full_edges = [full_ord[0] + (30,)] + full_ord[1:]
    full_weights = (F(1, 2),) * 7
    full_law = layer_distribution(full_edges, full_weights, theta)
    full_live = {out: set(range(6)).union({30}).difference(
        *(set(full_edges[i]) for i in out)) for out in full_law}
    for x in range(6):
        require(sum(full_law[out] for out in full_law if x in full_live[out])
                == target, "full ordinary survival")
    require(sum(full_law[out] for out in full_law if 30 in full_live[out])
            == 1 - theta * F(1, 2), "full center survival")
    p_star = sum(full_law[out] for out in full_law
                 if set(full_edges[0]) <= full_live[out])
    l_star = target * full_weights[0] * F(p_star.denominator, p_star.numerator)
    for x in range(6):
        mean_dx = F(0)
        saw_nonzero = False
        for out, mass in full_law.items():
            if x not in full_live[out]:
                continue
            rx = full_weights[1 + x] - 1
            if set(full_edges[0]) <= full_live[out]:
                rx += l_star
            saw_nonzero = saw_nonzero or (rx != 0)
            mean_dx += mass * rx
        require(saw_nonzero and mean_dx == 0, "full selection centering")


def star_switch(matching, center, arms, allowed):
    require(center in matching and disjoint(matching), "star center")
    require(len(arms) == 3 and all(len(e) == 3 and e in allowed for e in arms),
            "star list")
    require(all(len(set(center).intersection(e)) == 1 for e in arms),
            "star attachment")
    after = tuple(e for e in matching if e != center) + tuple(arms)
    require(disjoint(after), "star overlap")
    require(set(center) <= set().union(*map(set, arms)), "lost center")
    return after


def cyclic_triples(d):
    return tuple((i, d + j, 2 * d + (i + j) % d)
                 for i, j in product(range(d), repeat=2))


def star_tests(d):
    edges = cyclic_triples(d)
    size = 3 * d
    through = [[e for e in edges if x in e] for x in range(size)]
    require(all(len(group) == d for group in through), "regularity")
    centers = (edges[0], edges[d + 1])
    require(disjoint(centers), "initial matching")
    leaves_by_center = [[], []]
    # Check the unrestricted rooted matrix by direct path enumeration.
    counts = [[0] * size for _ in range(size)]
    valid_counts = [0] * size
    incident = [[sum(y in g for g in through[x]) if y != x else 0
                 for y in range(size)] for x in range(size)]
    for f in edges:
        for arms in product(*(through[x] for x in f)):
            pairs = [tuple(v for v in arm if v != x) for arm, x in zip(arms, f)]
            leaves = tuple(v for pair in pairs for v in pair)
            for i, x in enumerate(leaves):
                for j, y in enumerate(leaves):
                    if i != j:
                        counts[x][y] += 1
            if not disjoint((f, leaves)):
                continue
            trial = star_switch((f,), f, arms, edges)
            require(len(trial) == 3, "star gain")
            for x in leaves:
                valid_counts[x] += 1
            if f in centers and disjoint(centers + (leaves,)):
                leaves_by_center[centers.index(f)].append(arms)
    square = [[sum(incident[x][a] * incident[a][y] for a in range(size))
               for y in range(size)] for x in range(size)]
    for x in range(size):
        require(0 < valid_counts[x] <= 2 * d ** 4, "valid stars")
        require(sum(counts[x]) == 10 * d ** 4, "rooted normalization")
        for y in range(size):
            cube = sum(square[x][a] * incident[a][y] for a in range(size))
            require(counts[x][y] == d ** 3 * incident[x][y] + d * cube,
                    "star matrix")
    accepted = 0
    for left, right in product(*leaves_by_center):
        if disjoint(left + right):
            after = star_switch(centers, centers[0], left, edges)
            after = star_switch(after, centers[1], right, edges)
            require(len(after) == 6 and disjoint(after), "simultaneous stars")
            accepted += 1
    if d >= 7:
        require(accepted > 0, "parallel star coverage")
    return sum(valid_counts), accepted


def correction_test(degree):
    """Exact centered star law for one uniformly random center.

    This small law exercises the centering identities of Section 4,
    the Dirichlet polynomial filter, and the corrected-degree residual
    identity of Section 5. It need not have the concentration asserted
    at the large threshold.
    """
    size, d = 5, 4
    vertices = tuple(range(3 * size))
    # Remove a transversal so that the matrix has nonzero action
    # on vectors whose sum on each side is zero.
    edges = tuple(e for e in cyclic_triples(size) if e[1] != size + e[0])
    through = [[e for e in edges if x in e] for x in vertices]
    require(all(len(row) == d for row in through), "transversal")
    q = F(size - 1, size)
    stars = {}
    count = [0] * len(vertices)
    for f in edges:
        group = []
        for arms in product(*(through[x] for x in f)):
            leaves = tuple(y for g, a in zip(arms, f) for y in g if y != a)
            if disjoint((f, leaves)):
                group.append(leaves)
                for x in leaves:
                    count[x] += 1
        stars[f] = group
    single = [1 - F(c, 2 * d ** 4) for c in count]

    def combine(*args):
        return tuple(sum(s * v[i] for s, v in args) for i in vertices)

    def n_matrix(v):
        return tuple(F(1, d) * sum(v[y] for g in through[x] for y in g if y != x)
                     for x in vertices)

    def a_matrix(v):
        once = n_matrix(v)
        return combine((F(1, 2), once), (F(1, 2), n_matrix(n_matrix(once))))

    def p_matrix(v):
        return combine((1, v), (1, a_matrix(v)))

    def cosine_arg(v):
        return combine((1, v), (-F(1, 3), p_matrix(v)))

    def apply_filter(v):
        # h_j = T_j(1-P/3), g_j=(1-h_j)/P. The recurrence
        # g_{j+1}=2(1-P/3)g_j - g_{j-1} + 2/3 avoids inversion.
        h0, h1 = v, cosine_arg(v)
        g0 = (F(0),) * len(v)
        g1 = combine((F(1, 3), v))
        sh, sg = v, g0
        for _ in range(degree):
            sh = combine((1, sh), (2, h1))
            sg = combine((1, sg), (2, g1))
            h0, h1 = h1, combine((2, cosine_arg(h1)), (-1, h0))
            g0, g1 = g1, combine((2, cosine_arg(g1)), (-1, g0), (F(2, 3), v))
        norm = F(1, 2 * degree + 1)
        hv, gv = combine((norm, sh)), combine((norm, sg))
        require(combine((1, hv), (1, p_matrix(gv))) == v, "filter residual")
        return hv, gv

    total = (F(0),) * len(vertices)
    for f in edges:
        opts = [(e, q * F(len(edges), 2 * d ** 4)) for e in stars[f]]
        opts.extend(((x,), single[x]) for x in vertices)
        rows = [[(e, w) for e, w in opts if x in e] for x in vertices]

        def row_action(v):
            return tuple(sum(w * sum(v[y] for y in e if y != x)
                             for e, w in rows[x]) for x in vertices)

        r = tuple(sum(w for e, w in row) - 1 for row in rows)
        centered = tuple(0 if x in f else r[x] for x in vertices)
        total = combine((1, total), (1, centered))
        ad = combine((F(q.denominator, q.numerator), a_matrix(centered)))
        h, z = apply_filter(ad)
        u = combine((1, r), (-1, z))
        require(any(z[x] for x in vertices if x not in f),
                "zero correction at this center")
        residual = combine((-1, h), (-1, row_action(r)), (1, ad),
                           (1, row_action(z)), (-1, a_matrix(z)))
        for x in vertices:
            if x in f:
                continue
            real = sum(w * (1 - sum(u[y] for y in e)) for e, w in rows[x]) - 1
            require(real == residual[x] - r[x] * u[x], "correction identity")
    require(not any(total), "star centering")


def padding_test(degree):
    modulus = 2 * degree + 1
    edges = [(i, modulus + (i + j) % modulus,
              2 * modulus + (i + 2 * j) % modulus)
             for j in range(degree) for i in range(modulus)]
    pairs = set()
    counts = [0] * (3 * modulus)
    for n, edge in enumerate(edges, 1):
        for vertex in edge:
            counts[vertex] += 1
        for pair in combinations(edge, 2):
            require(pair not in pairs, "padding codegree")
            pairs.add(pair)
        if n % modulus == 0:
            require(set(counts) == {n // modulus}, "copy degree")


def validate_jobs(lists, length, degree, multiplicity):
    slots = {}
    pairs = {}
    for row in lists:
        require(len(row) >= length, "short list")
        require(all(len(e) == 2 for e in row) and disjoint(row), "row matching")
        for a, b in row:
            for v in (a, b):
                slots[v] = slots.get(v, 0) + 1
            edge = frozenset((a, b))
            pairs[edge] = pairs.get(edge, 0) + 1
    require(max(slots.values(), default=0) <= degree, "slot degree")
    require(max(pairs.values(), default=0) <= multiplicity, "pair multiplicity")


def switch_jobs(lists, old, reserve, padding, requests):
    """Implement Section 7. Protected indices are jobs or padding keys."""
    require(all(pair in lists[a] for a, pair in old.items()), "old list")
    occupied = tuple(old.values()) + tuple(padding.values())
    require(disjoint(occupied) and all(reserve.isdisjoint(e) for e in occupied),
            "initial slots")
    used = set()
    new = dict(old)
    for a, y, x, key, replacement in requests:
        require(a not in new and (y, x) in lists[a], "primary list")
        require(y in reserve and x not in reserve, "reserve direction")
        require(key not in used, "protected reuse")
        used.add(key)
        if key in padding:
            require(x in padding[key] and replacement is None, "padding donor")
        else:
            require(key in old and x in old[key], "donor")
            require(replacement in lists[key] and set(replacement) <= reserve,
                    "replacement list")
            new[key] = replacement
        new[a] = (y, x)
    require(disjoint(new.values()), "switch collision")
    require(all(pair in lists[j] for j, pair in new.items()), "switch list")
    return new


def test_jobs():
    rows = [((0, 1), (2, 3)), ((1, 4), (5, 6)), ((7, 8), (9, 10)),
            ((11, 12), (13, 14)), ((12, 15), (16, 17), (5, 19))]
    validate_jobs(rows, 2, 2, 1)
    old = {1: (1, 4), 4: (12, 15)}
    reserve = {0, 5, 6, 7, 11, 16, 17, 19}
    padding = {8: (8, 20, 21)}
    requests = [(0, 0, 1, 1, (5, 6)), (2, 7, 8, 8, None),
                (3, 11, 12, 4, (16, 17))]
    args = (rows, old, reserve, padding)
    for n in range(4):
        for subset in combinations(requests, n):
            result = switch_jobs(*args, subset)
            require(len(result) == len(old) + n, "job gain")
    must_reject("short list", validate_jobs, rows, 3, 2, 1)
    must_reject("row matching", validate_jobs, [((0, 1), (1, 2))], 2, 3, 1)
    must_reject("pair multiplicity", validate_jobs, rows + [rows[0]], 2, 3, 1)
    must_reject("slot degree", validate_jobs, rows, 2, 1, 1)
    must_reject("switch collision", switch_jobs, *args,
                requests[:2] + [(3, 11, 12, 4, (5, 19))])
    must_reject("replacement list", switch_jobs, *args, [(0, 0, 1, 1, (5, 16))])
    must_reject("donor", switch_jobs, *args, [(0, 0, 1, 4, (16, 17))])
    must_reject("padding donor", switch_jobs, *args, [(0, 0, 1, 8, None)])
    return 8



def valid_coloring(graph, lists, state):
    seen = set()
    for edge, color, row in zip(graph, state, lists):
        if color is None:
            continue
        if color not in row:
            return False
        for vertex in edge:
            if (vertex, color) in seen:
                return False
            seen.add((vertex, color))
    return len(graph) == len(state) == len(lists)


def transfer(graph, lists, state, hole, donor):
    require(state[hole] is None and state[donor] is not None, "hole direction")
    value = state[donor]
    require(value in lists[hole], "transfer list")
    neighbors = [i for i, edge in enumerate(graph)
                 if state[i] == value and not set(edge).isdisjoint(graph[hole])]
    require(neighbors == [donor], "nonunique donor")
    updated = list(state)
    updated[hole], updated[donor] = value, None
    require(valid_coloring(graph, lists, updated), "transfer invalid")
    return tuple(updated)


def finish(graph, lists, state, hole, color):
    require(state[hole] is None and color in lists[hole], "finish list")
    updated = list(state)
    updated[hole] = color
    require(valid_coloring(graph, lists, updated), "finish blocked")
    return tuple(updated)


def paths(palette_size):
    # -2 omits a possible edge, -1 makes a hole. Enumerate every
    # labeled simple graph on four vertices with every proper partial
    # coloring from this palette. Test common and nonuniform lists.
    complete = tuple(combinations(range(4), 2))
    palette = tuple(range(palette_size))
    counts = [0] * 7
    graphs = set()

    def walk(hole, state, path, before):
        depth = len(path)
        for value in lists[hole]:
            owners = [j for j in conflicts[hole] if state[j] == value]
            if not owners:
                colored = finish(graph, lists, state, hole, value)
                require(colored.count(None) + 1 == before, "chain gain")
                counts[depth] += 1
            elif len(owners) == 1 and owners[0] not in path:
                j = owners[0]
                nxt = transfer(graph, lists, state, hole, j)
                require(nxt.count(None) == before, "chain size")
                walk(j, nxt, path + (j,), before)

    for pattern in product(range(-2, palette_size), repeat=6):
        graph = tuple(e for e, c in zip(complete, pattern) if c != -2)
        graphs.add(graph)
        if -1 not in pattern:
            continue
        state = tuple(None if c == -1 else c for c in pattern if c != -2)
        common = (palette,) * len(graph)
        if not valid_coloring(graph, common, state):
            continue
        varied = tuple(tuple(c for c in palette if c == prior or
                             (c + j) % palette_size != 1)
                       for j, prior in enumerate(state))
        conflicts = tuple(tuple(j for j, f in enumerate(graph)
                                if i != j and (e[0] in f or e[1] in f))
                          for i, e in enumerate(graph))
        for lists in (common, varied):
            for i, c in enumerate(state):
                if c is None:
                    walk(i, state, (i,), state.count(None))
    require(len(graphs) == 64 and min(counts[1:4]) > 0, "chain coverage")
    return counts


def reject_tests():
    graph = ((1, 2), (0, 1), (2, 3))
    lists = ((0, 1),) * 3
    state = (None, 0, 0)
    must_reject("nonunique donor", transfer, graph, lists, state, 0, 1)
    must_reject("hole direction", transfer, graph, lists, state, 1, 0)
    must_reject("transfer list", transfer, graph, ((1,),) + lists[1:],
                (None, 0, 1), 0, 1)
    must_reject("finish blocked", finish, graph, lists, state, 0, 0)
    must_reject("finish list", finish, graph, lists, state, 0, 2)
    center = (0, 1, 2)
    bad = ((0, 3, 4), (1, 4, 5), (2, 6, 7))
    must_reject("star overlap", star_switch, (center,), center, bad, bad)
    must_reject("star list", star_switch, (center,), center, bad, bad[:2])
    must_reject("star center", star_switch, (), center, bad, bad)
    must_reject("local lemma", scales, 60, 60)
    must_reject("filtered error", scales, 72, 36)
    must_reject("pin envelope", scales, 72, 60, 51000)
    must_reject("Young off diagonal", scales, 72, 60, 50010, 60)
    must_reject("valid equalization", layer_distribution, [(0, 1), (1, 2)],
                [F(1), F(1)], F(3, 10))
    must_reject("raw probability", layer_distribution, [(0,)], [F(1)], F(2))
    return 14


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="full")
    full = parser.parse_args().mode == "full"
    hygiene = syntax()
    alpha = scales()
    scalar_checks()
    stop = layer_constants()
    bottlenecks()
    for n in range(1, 65 if full else 9):
        projection_coefficients(n)
        padding_test(n)
    test_selection()
    small = cyclic_triples(3)
    layer_distribution(small, [F(1, 3)] * len(small), F(1, 20))
    if full:
        for d in (4, 5, 6, 8):
            star_tests(d)
    star_tests(7)
    correction_test(6 if full else 2)
    paths(4 if full else 3)
    controls = test_jobs() + reject_tests()
    print(json.dumps({"alpha": str(alpha), "ast": hygiene,
                      "center_layers": stop, "negative_controls": controls,
                      "scope": "arithmetic and finite operators", "status": "PASS"},
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

