#!/usr/bin/env python3
"""Exact certificates and finite regression examples for proof.md. Python 3.9+."""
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
    allowed = {"ast", "collections", "fractions", "itertools", "math", "pathlib"}
    imports = [n.name for v in nodes if isinstance(v, ast.Import) for n in v.names]
    imports.extend(v.module if not v.level else "" for v in nodes if isinstance(v, ast.ImportFrom))
    foreign = sum(n not in allowed for n in imports)
    counts = (sum(isinstance(x, ast.Assert) for x in nodes),
              sum(isinstance(x, ast.Constant) and isinstance(x.value, (float, complex))
                  for x in nodes),
              sum(isinstance(x, ast.Div) for x in nodes),
              sum(isinstance(x, ast.Call) and
                  (getattr(x.func, "id", "") in banned or
                   getattr(x.func, "attr", "") in banned) for x in nodes) + foreign)
    check(counts == (0, 0, 0, 0), "AST")
    print("AST 0/0/0/0")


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



HALF = Q(1, 2)


RANKS = (1, 2, 3, 4, 5, 10, 100)
A0, B0, C0 = 100000, 1000000, 2000000


def profile(t, r=2):
    return r*t+1, (r*r-1)*t+r+1


def budget(t, r=2, stop=None, changed_f=None):
    s, leaves = profile(t, r)
    b = Q(s, leaves-1)
    alpha = 1-b
    lim = Q(r, r*r-1)
    check(lim-b == Q(1, (r*r-1)*(leaves-1)), "limiting gap")
    check(s*(leaves-1+r*r-1) < (s+r)*(leaves-1), "monotonicity")
    check(lim-b <= Q(1,t), "growing length gap")
    if r == 2:
        check(alpha == Q(t+1, 3*t+2) and Q(1,3) < alpha <= Q(2,5), "surplus")
        check((lim-b)*t <= Q(1,9), "log rounding")
        check(4*alpha-1 >= Q(1,3) and 3*alpha-1 >= 0, "reserve powers")
        check(3*alpha-b == 4*alpha-1 and 3*alpha-1+Q(1,3) <= 4*alpha-1,
              "load powers")
        check(2*alpha < 1 and 2*alpha > Q(1,3), "eligibility")
    else:
        check(2*lim <= Q(3,4), "higher initial")
        check(2-(2*r-1)*lim == Q(r-2,r*r-1) > 0, "higher supply")
        check(1-r*lim < 0 and 1-2*(r-1)*lim < 0 < 1-(r-1)*lim,
              "higher reserve")
    stop = b if stop is None else stop
    last = 0
    for h in range(1,s+1):
        f = (r*r-1)*h//r if h != s else leaves-1
        if changed_f and h in changed_f:
            f = changed_f[h]
        check(f-last >= 1, "transition discount")
        last = f
        check(h-stop*f >= 0, "late pin budget")
        if r != 2:
            check(f >= 2*h, "higher pin increments")
            if h == 1 and f == 2:
                check(1-2*lim >= Q(1,4), "rank four first pin")
            else:
                check(40*(h+1)-95*f < -120, "higher logarithms")
            continue
        if h != 1:
            check(h-1-Q(f-1,3) >= Q(h-1,4), "early pin budget")
            check(200*(h+1)-B0*f < -500000, "late logs")
        for x in (Q(0),Q(1,3),stop):
            a = max(Q(1,3)-x,0)
            power = h-f*x-(h-1)*a
            if x <= Q(1,3):
                check(power >= 1-x, "early envelope")
            else:
                check(power+2*x >= 2*stop, "late envelope")
            check(power >= 0 and power >= 3*a and power >= 2*a,
                  "sandwich and potential")
            check(x+(power+a)*HALF >= stop, "linear residual")
            check(x+power-a >= stop, "product residual")
            check(x+Q(3,4)*power >= stop, "individual change residual")
            check(a <= alpha and a+x <= stop, "weight floor")
    return s


def log_margins(rad=A0, loss=B0, reserve=C0, cutoff=50, moment=6, depth=100):
    check(moment > 3, "dependency logarithm")
    check(1000+moment-3*rad < -50000, "sandwich logarithm")
    check((1000+moment+rad)*HALF < 60000, "filter logarithm")
    check(60000+11000+30 < loss, "degree allowance")
    check(40000*HALF > 3000+depth and 40000*HALF > 10000+9000,
          "iteration contraction")
    check(depth > 0, "terminal suppression")
    check(2*loss-400 > 500000 and 500000*HALF > 40000+10, "late log envelope")
    check(reserve > loss+11 and reserve > 16+10+cutoff, "hole congestion")
    check(cutoff > 1, "heavy-slot entropy")
    check(4*reserve-10 > 0 and 4*reserve-10 > 3*reserve+cutoff, "trimmed supply")
    check(4+3+19+3 < 40 and 6+4+3 < 15 and 96+2 < 112, "rank logs")


def exponent_checks():
    log_margins()
    rows = 0
    for r in (2,3,4,5,8):
        for t in RANKS:
            rows += budget(t,r)
    benchmarks = (HALF,Q(49999,100000),Q(2,5),Q(3,8),Q(1,3))
    check(all(a > b for a,b in zip(benchmarks,benchmarks[1:])), "comparison")
    check(Q(3334,10000)-Q(1,3)==Q(1,15000), "explicit power")
    check(Q(1668,5003) < Q(3334,10000), "fixed path example")
    check(Q(3,8)-Q(1,3) == Q(1,24), "power decrease")
    print("Exact pin budgets", rows, "lengths", *RANKS)
    print("Fixed surplus exponents", *(str(Q(t+1,3*t+2)) for t in RANKS))


def exchange(old, new, covering=True, tree=True, target_cycle=None):
    old, new = [set(e) for e in old], [set(e) for e in new]
    check(all(len(e) == 3 for e in old+new), "triple sizes")
    check(sum(map(len,old)) == len(set().union(*old)), "overlapping centers")
    check(sum(map(len,new)) == len(set().union(*new)), "intersecting insertions")
    t, s = len(old), len(new)
    arcs = [(i,t+j) for i,f in enumerate(old) for j,g in enumerate(new) for _ in f & g]
    comp = {0}
    for _ in range(t+s):
        comp.update(i for a,b in arcs if a in comp or b in comp for i in (a,b))
    check(len(comp) == t+s, "disconnected difference")
    oldpts, newpts = set().union(*old), set().union(*new)
    x, y = len(oldpts-newpts), len(newpts-oldpts)
    cycle = len(arcs)-t-s+1
    if covering:
        check(x == 0, "old point released")
    if tree:
        check(cycle == 0, "cycle in tree")
    if target_cycle is not None:
        check(cycle == target_cycle, "wrong Betti number")
    check(cycle == 2*t-s+1-x and y == 2*s-t+1-cycle and y-x == 3*(s-t),
          "exchange count")
    if covering and tree:
        check((s,y)==profile(t), "covering scale")
        val = lambda z: (z*z*79+7*z+4)%173
        check(sum(sum(map(val,e)) for e in new)-sum(sum(map(val,e)) for e in old)
              == sum(map(val,newpts-oldpts)), "signed incidence")
    return cycle, x, y


def path(t, offset=0):
    old = [tuple(range(offset+3*j,offset+3*j+3)) for j in range(t)]
    new, pos = [], offset+3*t
    for j in range(t-1):
        new.append((old[j][1],old[j+1][0],pos))
        pos += 1
    for x in sorted(set().union(*old)-set().union(*new)):
        new.append((x,pos,pos+1))
        pos += 2
    return old,new


def compressed(t, r=2):
    k = r+1
    core = [[i,i+1] for i in range(t-1)]
    for i in range(t):
        core.extend([[i]]*(k-sum(i in e for e in core)))
    edges = []
    u = t
    for e in core:
        edges.append(set(e) | set(range(u,u+k-len(e))))
        u += k-len(e)
    check((len(edges),u-t)==profile(t,r), "compressed positions")
    return edges, u


def close(pins, edges, threshold=2):
    now = set(pins)
    while True:
        prior = len(now)
        for e in edges:
            if len(e & now)>=threshold:
                now.update(e)
        if len(now)==prior:
            return frozenset(now)


def all_pins(t,r,threshold=2):
    edges,n = compressed(t,r)
    states = {frozenset()}
    queue = [frozenset()]
    height = {frozenset(): -1}
    moves = 0
    for P in queue:
        for v in range(n):
            if v in P:
                continue
            S = close(P | {v},edges,threshold)
            a = sum(e<=S for e in edges)
            h = len(S)-1-(r-1)*a
            check(h == height[P]+1, "closure rank")
            check(all(e<=S or len(e & S)<=1 for e in edges), "unsaturated pair")
            moves += 1
            if S in states:
                continue
            states.add(S)
            queue.append(S)
            height[S] = h
            check(len(S)<=r*h+1, "pin branching")
            upper = (r*r-1)*h//r if h < len(edges) else n-t-1
            check(len(S-set(range(t)))-1 <= upper, "closed leaf bound")
            # Count components via connectedness within complete edges.
            unseen = set(S)
            components = 0
            while unseen:
                group = {min(unseen)}
                for e in edges*len(edges):
                    if e <= S and group & e:
                        group.update(e)
                unseen -= group
                components += 1
            check(h==a+components-1, "closed forest")
    return len(states),moves


def walk_profile(t, missing=False):
    old,new = path(t)
    leaves = set().union(*new)-set().union(*old)
    dist = Counter()
    adj = defaultdict(set)
    for e in old+new:
        for x in e:
            adj[x].update(e)
    for x in leaves:
        Qs = [x]
        depth = {x:0}
        for y in Qs:
            for z in adj[y]:
                if z not in depth:
                    depth[z] = depth[y]+1
                    Qs.append(z)
        dist.update(depth[y] for y in leaves if y != x)
    check(all(j%2==1 for j in dist), "odd distances")
    if missing:
        del dist[3]
    poly = [Q(1)]+[Q(dist[i],len(leaves)*2**i) for i in range(1,max(dist)+1)]
    check(sum(v*(-1)**i for i,v in enumerate(poly))==0, "walk kernel")
    check(sum(v*2**i for i,v in enumerate(poly))==len(leaves), "walk row sum")
    check(poly[1]==Q(t+2,len(leaves))>=Q(1,3), "walk domination")
    return poly


def shapes():
    for t in RANKS:
        old,new = path(t)
        exchange(old,new)
        walk_profile(t)
        old2,new2 = path(t,10000)
        check(len(set().union(*(new+new2)))==3*len(new+new2) and
              set().union(*(old+old2))<=set().union(*(new+new2)), "simultaneous paths")
        for c in range(t+1):
            s = 2*t+1-c
            check(3*t-(t+s)+1==c and 3*s-3*t==3*(t+1-c), "Betti algebra")
        for s in range(t+1,2*t+2):
            x,y = 2*t-s+1,2*s-t+1
            check(y-x==3*(s-t) and s*2<=2*(y-1), "release identity")
        beta = Q(2*t+1,2*t+4)
        check(t+1-beta*(t+2) > 0 and t+1-(1-Q(1,t+2))*(t+2) == 0, "cascade scale")
    old = [(0,1,2),(3,4,5),(6,7,8)]
    hub = [(0,3,6)]+[(v,20+2*v,21+2*v) for v in (1,2,4,5,7,8)]
    exchange(old,hub)
    ring = [(0,3,9),(4,6,10),(7,1,11),(2,12,13),(5,14,15),(8,16,17)]
    exchange(old,ring,tree=False,target_cycle=1)
    exchange([(0,1,2)],[(0,1,3),(2,4,5)],tree=False,target_cycle=1)
    partial = [(0,10,11),(1,3,12),(4,6,13),(7,14,15)]
    check(exchange(old,partial,False)==(0,3,6), "partial trace")
    totals = [all_pins(t,r) for r,t in ((2,1),(2,2),(2,3),(2,4),(3,1),(3,2))]
    print("Closed pin sets", sum(x for x,_ in totals), "pin additions", sum(y for _,y in totals))
    reject("bridge with extra cycle",lambda:exchange(old,ring),"cycle in tree")
    reject("parallel intersection counted once",
           lambda:exchange([(0,1,2)],[(0,1,3),(2,4,5)],tree=False,target_cycle=0),
           "wrong Betti number")
    reject("lost old points",lambda:exchange(old,partial),"old point released")
    reject("shared center",lambda:exchange(old+[(8,9,10)],hub),"overlapping centers")
    reject("repeated leaf",lambda:exchange(old,hub+[(20,21,22)]),"intersecting insertions")
    reject("two disconnected augmentations",
           lambda:exchange(old,hub+[(99,100,101)]),"disconnected difference")
    reject("too many pins forced",lambda:all_pins(1,2,1),"closure rank")
    reject("pair left open",lambda:all_pins(1,2,3),"unsaturated pair")
    reject("omitted odd walk",lambda:walk_profile(4,True),"walk kernel")



def eye(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]


def apply(A, v):
    return [dot(row,v) for row in A]


def mul(A,B):
    cols=list(zip(*B))
    return [[dot(row,col) for col in cols] for row in A]


def plus(A,B,k=1):
    return [add(x,y,k) for x,y in zip(A,B)]


def times(A,c):
    return [scale(row,c) for row in A]


def psd(A, label):
    n=len(A)
    check(all(A[i][j]==A[j][i] for i in range(n) for j in range(i)), "symmetry")
    B=[list(row) for row in A]
    for i in range(n):
        check(B[i][i]>=0,label)
        if not B[i][i]:
            check(not any(B[i][i:]),label)
            continue
        for j in range(i+1,n):
            c=Q(B[j][i],B[i][i])
            B[j]=add(B[j],B[i],-c)


def polynomial(P,coeff):
    unit=eye(len(P))
    out=times(unit,0)
    for a in reversed(coeff):
        out=plus(mul(P,out),unit,a)
    return out


def filter_check(P,ell,R,normalization=1):
    arg=[Q(1),-Q(2,ell)]
    prev,cur,total=[Q(1)],arg,[Q(1)]
    for _ in range(R):
        total=poly_add(total,cur,2)
        prev,cur=cur,poly_add(scale(poly_mul(arg,cur),2),prev,-1)
    coeff=scale(total,Q(normalization,2*R+1))
    check(coeff[0]==1, "filter at kernel")
    h=polynomial(P,coeff)
    g=polynomial(P,scale(coeff[1:],-1))
    unit=eye(len(P))
    check(plus(mul(P,g),h)==unit,"filtered inverse")
    psd(P,"Gram positivity")
    psd(plus(times(unit,ell),P,-1),"spectral interval")
    psd(plus(times(unit,ell),mul(P,mul(h,h)),-(2*R+1)**2),"suppression")
    psd(plus(unit,mul(h,h),-1),"bounded residual")
    psd(plus(times(unit,4*R*R),mul(P,mul(g,g)),-1),"inverse energy")
    return h,mul(g,plus(P,unit,-1))


def gram_examples():
    n=9
    N=times(eye(n),0)
    for a,b,c in product(range(3),repeat=3):
        e=(a,b+3,c+6)
        for i,j in product(e,repeat=2):
            if i!=j:
                N[i][j]+=Q(1,9)
    unit=eye(n)
    null=[1]*3+[-1]*3+[0]*3
    tests=0
    for t in (1,2,3,4,5,10):
        P=polynomial(N,walk_profile(t))
        check(not any(apply(P,null)), "incidence kernel")
        psd(plus(times(P,3),plus(unit,N),-1),"base domination")
        for R in (1,2,5,12):
            filter_check(P,3*t+3,R)
            tests+=1
    print("Walk Gram PSD and polynomial cases",tests)
    reject("filter constant doubled",lambda:filter_check(P,33,4,2),"filter at kernel")
    reject("negative Gram energy",lambda:psd(plus(P,unit,-1),"Gram positivity"),
           "Gram positivity")


def iterate(t,J=5,wrong_sign=False,center=True,diag=True,bias=False,omit=False):
    # Four equal ordinary blocks on a cycle. Each label has t private center
    # indices. Every such index has target exactly 1/2. Work in the space
    # of block-constant vectors, where the incidence matrix has a kernel.
    n=4
    ell=3*t+3
    check(ell%2==0,"equal blocks")
    b=ell//2
    blocks=[frozenset(range(b*i,b*(i+1))) for i in range(n)]
    pairs=[(i,(i+1)%n) for i in range(n)]
    labels=[blocks[i]|blocks[j]|frozenset(range(n*b+t*i,n*b+t*(i+1))) for i,j in pairs]
    theta=Q(1,8*(ell+t))
    q=1-theta
    law=layer(labels,[HALF]*n,theta)
    states=[]
    for taken,prob in sorted(law.items()):
        free=free_set(labels,taken)
        flags=[int(x<=free) for x in blocks]
        avail=[int(e<=free) for e in labels]
        states.append(dict(p=prob,I=flags,available=avail))
    den=[sum(d["p"]*d["available"][i] for d in states) for i in range(n)]
    check(all(d!=q**ell*(1-theta*HALF)**t for d in den), "dependent label flags")
    P=times(eye(n),0)
    for pair in pairs:
        for x,y in product(pair,repeat=2):
            P[x][y]+=b*HALF
    check(not any(apply(P,[1,-1,1,-1])), "cycle kernel")
    true_gram=P
    if bias:
        P=plus(times(P,Q(96,97)),eye(n),Q(ell,97))
    D0=times(plus(true_gram,P,-1),q)
    A=plus(P,eye(n),-1)
    h,T=filter_check(P,ell,4)
    check(mul(P,T)==plus(A,mul(h,A),-1),"Gram transfer")
    def mean(key):
        return [sum(d["p"]*d[key][x] for d in states) for x in range(n)]
    for d in states:
        w=[Q(q*HALF*a,p) for p,a in zip(den,d["available"])]
        M=times(P,0)
        for i,pair in enumerate(pairs):
            for x,y in product(pair,repeat=2):
                M[x][y]+=w[i]*b
        d["w"],d["M"]=w,M
        d["r"]=[sum(w[i] for i,e in enumerate(pairs) if x in e)-1 for x in range(n)]
        d["d"]=[a*r for a,r in zip(d["I"],d["r"])]
        d["Z"],d["F"],d["K"],d["PZ"],d["res"]=[[Q()]*n for _ in range(5)]
        d["Dr"]=apply(A,d["d"])
    check(not any(mean("d")),"initial exact centering")
    check(all(sum(d["p"]*d["M"][x][y] for d in states)==q*true_gram[x][y]
              for x,y in product(range(n),repeat=2)), "mean Gram")
    active=0
    for j in range(J):
        for d in states:
            d["z"]=scale(apply(T,d["d"]),Q(1,q))
            d["sums"]=[sum(d["z"][x]*b for x in pair) for pair in pairs]
        check(not any(mean("z")),"potential centered")
        k=[Q(sum(d["p"]*d["available"][i]*d["sums"][i] for d in states),den[i])
           if center else Q() for i in range(n)]
        check(all(sum(d["p"]*d["available"][i]*(d["sums"][i]-k[i]) for d in states)==0
                  for i in range(n)),"option conditional mean")
        sign=(-1)**j if wrong_sign else 1
        active+=int(any(k))
        for d in states:
            mz=apply(d["M"],d["z"])
            pz=apply(P,d["z"])
            ad=apply(A,d["d"])
            check(scale(pz,q)==add(ad,apply(h,ad),-1),"filtered signal")
            kstar=[sum(d["w"][i]*k[i] for i,e in enumerate(pairs) if x in e)
                   for x in range(n)]
            f=add(add(mz,kstar,-1),pz,-1)
            nxt=add(apply(plus(d["M"],true_gram,-q),d["z"]),kstar,-1)
            predicted=[a*v+(a-q)*p for a,v,p in zip(d["I"],f,pz)]
            if not omit:
                predicted=add(predicted,apply(D0,d["z"]),-1)
            check(nxt==predicted,"signal recurrence")
            d["Z"]=add(d["Z"],d["z"],sign)
            d["PZ"]=add(d["PZ"],pz,sign)
            d["F"]=add(d["F"],f,sign)
            d["K"]=add(d["K"],k,sign)
            d["res"]=add(d["res"],apply(h,ad),-sign)
            d["d"]=nxt
        check(not any(mean("d")), "recentered edge signal")
    corrected=0
    for d in states:
        y=add(d["F"],d["r"])
        v=[Q(u,1+r if diag else 1) if a else Q() for u,r,a in zip(y,d["r"],d["I"])]
        nw=[d["w"][i]*(1+b*sum(d["Z"][x]-v[x] for x in pair)-d["K"][i])
            for i,pair in enumerate(pairs)]
        IF=[i*f for i,f in zip(d["I"],d["F"])]
        smooth=add(d["Dr"],apply(A,add(IF,[(i-q)*z for i,z in zip(d["I"],d["PZ"])])))
        smooth=add(smooth,apply(A,apply(D0,d["Z"])),-1)
        lhs=add(scale(d["PZ"],q),smooth,-1)
        rhs=add(d["res"],apply(A,d["d"]),-1)
        check(lhs==rhs,"telescoping")
        for x in range(n):
            if not d["I"][x]:
                continue
            actual=sum(nw[i] for i,pair in enumerate(pairs) if x in pair)-1
            lv=dot(d["M"][x],v)-(1+d["r"][x])*v[x]
            check(actual==d["PZ"][x]-lv,"diagonal removal")
            check(actual==Q(rhs[x]+smooth[x],q)-lv,"full residual")
            corrected+=1
    check(active==J and corrected>0,"nontrivial iterations")
    return len(states),corrected


def matrix_moment():
    # Direct resampling on a noncommuting symmetric matrix polynomial.
    probs=(Q(1,3),Q(2,5),Q(3,7))
    outcomes=list(product(range(2),repeat=3))
    def weight(x):
        w=Q(1)
        for p,a in zip(probs,x):
            w*=p if a else 1-p
        return w
    def mat(x):
        i,j,k=x
        return [[2*i+k,i*j-k],[i*j-k,j+2*i*k]]
    def trace(B):
        return B[0][0]+B[1][1]
    def expectation(fn):
        M=times(eye(2),0)
        for x in outcomes:
            M=plus(M,fn(x),weight(x))
        return M
    avg=expectation(mat)
    # The product-space inverse generator divides the centered subset
    # components by their numbers of distinct coordinates.
    g={}
    y={x:plus(mat(x),avg,-1) for x in outcomes}
    for x in outcomes:
        v=times(eye(2),0)
        for mask in range(1,8):
            for z in outcomes:
                c=Q(weight(z),bin(mask).count("1"))
                for j in range(3):
                    if mask & (1<<j):
                        c*=Q(int(x[j]==z[j]),probs[j] if z[j] else 1-probs[j])-1
                v=plus(v,mat(z),c)
        g[x]=v
    check(mul(y[outcomes[1]],y[outcomes[3]])!=mul(y[outcomes[3]],y[outcomes[1]]),
          "noncommuting model")
    trace4=Q()
    diff=Q()
    for x in outcomes:
        cube=mul(y[x],mul(y[x],y[x]))
        trace4+=weight(x)*trace(mul(cube,y[x]))
        test=times(eye(2),0)
        for j,p in enumerate(probs):
            z=x[:j]+(1-x[j],)+x[j+1:]
            w=1-p if x[j] else p
            grad=plus(g[x],g[z],-1)
            test=plus(test,grad,w)
            other=mul(y[z],mul(y[z],y[z]))
            diff+=HALF*weight(x)*w*trace(mul(grad,plus(cube,other,-1)))
        check(test==y[x],"inverse generator")
    check(diff==trace4>0, "trace symmetrization")
    print("Matrix resampling states",len(outcomes),"trace identity exact")


def total_test(delete=True):
    edges=[(0,1),(0,1),(1,2),(2,0)]
    lists=[(0,1,2,3),(1,2,3,4),(0,2,3,4),(0,1,3,4)]
    cases=correct=0
    for vc in product(range(4),repeat=3):
        if any(vc[x]==vc[y] for x,y in edges):
            continue
        remaining=[set(L)-({vc[x],vc[y]} if delete else {vc[x]})
                   for L,(x,y) in zip(lists,edges)]
        check(all(len(R)>=len(L)-2 for L,R in zip(lists,remaining)), "loss two")
        for ec in product(*lists):
            cases+=1
            independent=all(ec[i]!=ec[j] or not set(edges[i]) & set(edges[j])
                            for i,j in combinations(range(4),2))
            original=independent and all(c!=vc[x] and c!=vc[y] for c,(x,y) in zip(ec,edges))
            via=independent and all(c in R for c,R in zip(ec,remaining))
            check(original==via,"endpoint deletion")
            correct+=int(original)
    check(0<correct<cases,"total diversity")
    print("Total assignments",cases,"proper",correct)



def schedule():
    grid=1<<96
    low=high=grid
    den=100*grid**2
    steps=0
    while low*100>grid:
        low=(low*den-low**3)//den
        high=(high*den-high**3+den-1)//den
        if low*100>grid:
            check(steps<510000,"freezing termination")
        steps+=1
    check(100*high<=grid and 200*low>grid and steps<=500000, "freezing cutoff")
    check(Q(1,100)*Q(100,97)<Q(1,32), "center target")
    check(Q(3,2)*Q(1,32)<Q(1,4) and Q(1,4)+Q(1,100)<Q(1,3),
          "center reserve")
    for t in RANKS[:4]:
        s,l=profile(t)
        f=[0]+[3*i//2 for i in range(1,s)]+[l-1]
        u=1-Q(1,8*(t+l))
        for start in range(1,s+1):
            for trans in combinations(range(9),start-1):
                level=start
                cost=Q(1)
                for step in range(9):
                    if step in trans:
                        level-=1
                    else:
                        cost*=u**(-f[level])
                check(level==1 and cost<=u**(-9*f[start]+sum(8-i for i in trans)),
                      "discounted pin schedule")
    print("Freezing cutoff bracket at layer",steps)


def local_obstruction(depth=2, relax=False):
    D=4
    palette=set(range(5))
    central=[{0,1},{2,3}]
    visited=[]
    def root(missing,incoming,parent_color,h):
        forbidden=set(missing) | {incoming}
        choices=[]
        for c in sorted(palette-forbidden):
            banned={c}|missing
            if not relax:
                banned.add(incoming)
            allowed=sorted(palette-banned)
            if relax and incoming in allowed:
                allowed=[incoming]
            childmissing={allowed[0]}
            leaves=childmissing|{c}
            feasible=root(childmissing,c,incoming,h-1) if h else leaves
            choices.append(sorted(feasible))
        check(len(choices)==D-1,"branch count")
        possible=set()
        for pick in product(*choices):
            if len(set(pick))==len(pick):
                possible.update(palette-set(pick))
        visited.append(parent_color)
        check(possible==((missing|{incoming}) & palette),"frozen boundary")
        return possible
    a,b=[root(m,None,None,depth) for m in central]
    check(not a&b, "blocked central edge")
    return len(visited)


def trim_example():
    # The first two groups have a common heavy resource. Seven disjoint
    # good pairs remain after pruning. Each witness can occur at most
    # three times, and the disjoint-witness certificate must use new marks.
    opts=[(2*i,2*i+1) for i in range(19)]
    reserve={i:((1000 if i<24 and i%2==0 else 2000+i),3000+i) for i in range(38)}
    tally=Counter(z for e in opts for f in e for z in reserve[f])
    heavy={z for z in tally if tally[z]>6}
    check(heavy=={1000},"heavy resource detection")
    good=[e for e in opts if not any(heavy.intersection(reserve[f]) for f in e)]
    check(len(good)==7 and all(tally[z]<=6 for e in good for f in e for z in reserve[f]),
          "trim capacity")
    # Exhaustive maximum-degree-three graphs on five witness labels.
    cnt=0
    pairs=list(combinations(range(5),2))
    for bits in product((0,1),repeat=len(pairs)):
        edges=[e for flag,e in zip(bits,pairs) if flag]
        if not edges or max(Counter(v for e in edges for v in e).values())>3:
            continue
        free=set(range(5))
        for e in edges:
            if set(e)<=free:
                free.difference_update(e)
        check(6*((5-len(free))//2)>=len(edges),"witness extraction")
        cnt+=1
    print("Witness conflict graphs",cnt,"boundary vertices",local_obstruction())


def negative():
    reject("overshooting terminal threshold",lambda:budget(4,stop=Q(2,3)),"late pin budget")
    reject("missing pin discount",lambda:budget(3,changed_f={2:1}),"transition discount")
    reject("radius too large",lambda:log_margins(rad=1000),"sandwich logarithm")
    reject("radius too small",lambda:log_margins(rad=900000),"filter logarithm")
    reject("insufficient loss margin",lambda:log_margins(loss=3000),"degree allowance")
    reject("dependency domination",lambda:log_margins(moment=2),"dependency logarithm")
    reject("constant contraction",lambda:log_margins(depth=0),"terminal suppression")
    reject("too little slot capacity",lambda:log_margins(reserve=B0),"hole congestion")
    reject("no trimming cost",lambda:log_margins(cutoff=0),"heavy-slot entropy")
    reject("qualifying marks dropped",lambda:one_edit(0),"one-edit domination")
    reject("product survival substituted",lambda:selection_test(False),"exact joint denominator")
    reject("bias inside filter",lambda:iterate(3,bias=True,omit=True),"signal recurrence")
    reject("alternating signs",lambda:iterate(3,wrong_sign=True),"telescoping")
    reject("unconditional potentials",lambda:iterate(3,center=False),"option conditional mean")
    reject("diagonal omitted",lambda:iterate(3,diag=False),"diagonal removal")
    reject("noninvertible slope",lambda:padding(4,3),"cross-part inverse")
    reject("parallel padding",lambda:padding(3,1),"padding pair")
    reject("single endpoint deletion",lambda:total_test(False),"endpoint deletion")
    reject("incoming color left usable",lambda:local_obstruction(relax=True),"frozen boundary")
    check(len(controls)>=20 and len(controls)==len(set(controls)), "control count")
    print("Semantic negative controls",len(controls))


def main():
    ast_check()
    exponent_checks()
    shapes()
    schedule()
    multi_layer()
    print("Rank eleven states",rank_eleven(),"single mark changes",one_edit())
    matrix_moment()
    gram_examples()
    print("Five correction rounds (states, live block rows)",*(iterate(t) for t in (1,3,5)))
    print("Six rounds with nonzero Gram bias",iterate(3,6,bias=True))
    switches()
    edge_reduction()
    total_test()
    trim_example()
    negative()
    print("PASS")


if __name__=="__main__":
    main()

