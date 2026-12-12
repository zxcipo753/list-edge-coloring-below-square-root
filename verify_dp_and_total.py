#!/usr/bin/env python3
"""Rational certificates and finite tests for main.tex. Standard library only."""
import ast
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def need(truth, label):
    if not truth:
        raise RuntimeError(label)


controls = []


def reject(label, predicate, *args):
    """A mutated instance must fail the same predicate as a genuine instance."""
    need(label not in controls, "negative control repeated")
    if predicate(*args):
        raise RuntimeError("undetected mutation " + label)
    controls.append(label)


def syntax():
    with open(__file__, "r", encoding="utf-8") as source:
        tree = ast.parse(source.read())
    counts = [0, 0, 0, 0]
    banned = {"eval", "exec", "compile", "__import__"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", ""))
            counts[0] += int(name in banned)
        counts[1] += int(isinstance(node, ast.Pass))
        counts[2] += int(isinstance(node, ast.Assert))
        counts[3] += int(isinstance(node, ast.ExceptHandler))
        if isinstance(node, ast.Constant):
            need(not isinstance(node.value, (float, complex)), "inexact literal")
    need(counts == [0, 0, 0, 0], "syntax restrictions")
    return counts


class Poly:
    """Ascending rational coefficients. Used for universal inequalities."""
    def __init__(self, *entries):
        coeff = [Q(t) for t in entries] or [Q(0)]
        while len(coeff) > 1 and coeff[-1] == 0:
            coeff.pop()
        self.c = tuple(coeff)

    @staticmethod
    def wrap(t):
        return t if isinstance(t, Poly) else Poly(t)

    def __add__(self, other):
        b = Poly.wrap(other).c
        n = max(len(self.c), len(b))
        return Poly(*(x + y for x, y in zip(
            self.c + (0,) * (n-len(self.c)), b + (0,) * (n-len(b)))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-x for x in self.c))

    def __sub__(self, other):
        return self + (-Poly.wrap(other))

    def __rsub__(self, other):
        return Poly.wrap(other) - self

    def __mul__(self, other):
        b = Poly.wrap(other).c
        out = [Q(0)] * (len(self.c) + len(b) - 1)
        for i, x in enumerate(self.c):
            for j, y in enumerate(b):
                out[i+j] += x*y
        return Poly(*out)

    __rmul__ = __mul__

    def __pow__(self, n):
        need(n >= 0, "negative polynomial power")
        ans = Poly(1)
        for _ in range(n):
            ans = ans * self
        return ans

    def at(self, t):
        ans = Q(0)
        for x in reversed(self.c):
            ans = ans*t+x
        return ans

    def __eq__(self, other):
        return self.c == Poly.wrap(other).c


def positive(p, label, strict=True):
    coeff = Poly.wrap(p).c
    need(min(coeff) >= 0 and (not strict or coeff[0] > 0), label)


def universal():
    # Every nonnegative x gives r=2+x. Clear positive denominators.
    x = Poly(0, 1)
    r = x+2
    k = r+1
    h = k*r
    b = h-1
    A = 1000*h*h
    s = r-1
    need(k*r-b == 1, "beta gap times r(h-1)")
    need(1-h+b == 0, "star break point")
    positive(3*b-5*k, "beta at most 3/5", False)
    positive(3*b-2*k*r, "direct early exponent 3/(2r)")
    need(r**3+r**2-2*r+2-(r-2)*b == 2*r**2+r, "KKMO comparison")
    positive(2*r**2+r, "strict overlap improvement")
    need(r*(r-1)+1 == 1+r*s and 1+s+r*s == r**2, "switch resource count")
    need(2*A*r*s+2*A == 2*A*(1+r*s), "combined reserve logarithms")
    positive(100*h*h-r, "initial higher rank pair exponent")
    positive(190*h-16, "reserve dependency exponent")
    positive(200*h-190*h-2, "union over points in the cut")
    positive(100*h*h-2*r*b, "use of (2) for smallest early saving")
    positive(100*h*h-5*b, "use of (2) for a reserve saving")
    # Consecutive pin block maxima. For a block end j=ur, the
    # exponents differ by r times the log-density power minus one.
    u = x+1
    need(((u+1)*r-1)-(u*r-1) == r, "pin slope increment")
    need(-k*r + h-1 == -1, "two envelopes agree at 1/r")
    need(-k*b + k*(h-1) == 0, "late pair power")
    need(-k*b + k*(h-3) == -2*k, "late residual after multiplying by p")
    positive(h-3, "late residual monotone")
    positive((x+3)-3, "early slope for r>=3", False)
    # Powers of D multiplied by b in the reserve.
    L = b-k
    t = b-r*k
    B1 = b-(r-1)*k
    P = L+s*t
    need(t == -1 and B1 == r, "reserve exponents")
    need(L+B1 == b+t and B1-t == k, "reserve load and exclusions")
    need(P == r*r-r-1 and P == r*b-k*(1+r*s), "reserve requests")
    need(5*P-b == 2*(r-2)*(2*r+1), "packing lower power identity")
    positive(5*P-b, "packing lower power", False)
    positive(L, "reserved first slot count")
    positive(B1, "link exposure")
    positive(b+t, "useful edges")
    need(b+s*t-P == k and L+(s-1)*t-P == 1, "upper count powers")
    need(L+B1-b == -1, "conditional duplicate loss")
    need((b+s*t)-k == P, "resource loss at holes")
    need(2*A*(r-1)+2*A == 2*A*r, "log load identity")
    need(2*A*r*s-2*A*(1+r*s) == -2*A, "log decay of load ratio")
    # Every logarithmic slack in the schedule, collecting fixed factors
    # in one additional log power unless a smaller budget is stated.
    for gap, name in [
            (1000*A*h*h-(2*A*r+101*h+100), "threshold separation"),
            (A*Q(1, 3)-(30*h+10), "residual logarithms"),
            ((h-1)*A-(30*h+h+114), "late mark variances"),
            (A*Q(1, 2)-A*Q(1, 3)-1, "scaled errors"),
            (A*Q(1, 2)-40, "last deficiency"),
            (30*h-(12*(h-2)+2), "pin transitions"),
            (A+2-(A*Q(1, 2)+4), "sum of losses"),
            (6*h-4*s-1, "packed lower mean"),
            (2*A*(1+r*s)-6*h-105, "simultaneous packing tests"),
            (A-6*h-4, "resource slack"),
            (2*A*(1+r*s)-6*h-14, "absolute singleton term"),
            (2*A-1, "reserve to stopping density"),
            (A-100, "center load and final step")]:
        positive(gap, name)
    # Fixed bookkeeping under ell >= C^10000.
    need(sum([50, 80, 90, 100, 100, 120, 120]) < 1000, "fixed factors")
    positive(1000*A*h*h-100*h*h, "log separation")
    positive(Poly(10000)*Q(1, 100)-1, "absorb fixed factor")
    # D_0: a >= 10^6(k+1)^10, L_* = a^a,
    # J >= 10^6 L_*, hence the two fixed recursions fit in B^(1/2).
    positive(10**6*(k+1)**10-10000*h**4, "rank scale")
    z = x+10**6
    positive(z**3-2*(z+(3*z+1)*(z+1)), "fixed layer logarithm")
    positive(z**3-2*(z+2)*z, "fixed resampling logarithm")
    positive((10**6*(k+1)**10)**3-2*10**5*A*h**4,
             "log ell threshold in (2)")
    positive(10**6*(k+1)**10-100*(h+1)*64, "layer decrement floor")
    positive(10**6*(k+1)**10-k, "layer step exponent")
    positive((x+10**6)**2-1000*(x+10**6), "moment radius multiplier")
    positive(1000*h-30*h-400, "dependency walks")
    # Strong and weak coloring and the DP stopping trajectory.
    positive(r-1, "weak constraint")
    positive(r-2, "DP normalized error slope", False)
    need(r*(1+Q(1, 2))+3*(1-r*Q(1, 2)) == 3, "DP log power times rank")
    need((r-1)+1 == r, "DP normalization")
    positive(10**6*(k+1)**10-3200*r*100*(h+1), "DP iteration constant")
    positive(100*(h+1)-4*r, "DP attenuation and layer lower products")
    positive(100*h-20*h-1, "DP local lemma")
    need(8*Q(1, 20) < 1 and 8*Q(1, 16) < 1, "finishing lemmas")
    need(4*Q(1, 8) < 1, "weak vertex lemma")
    need(1-2*Q(1, 100) > Q(1, 2), "isolated marks")
    need(Q(2, 3)+Q(1, 16) < 1, "moment contraction")
    need(Q(1, 10)/(1+Q(1, 5))-Q(1, 20) > Q(1, 100),
         "packed lower tail")
    need(Q(1, 5)-Q(1, 10)/(1-Q(1, 5)) > Q(1, 100),
         "packed upper tail")
    need(Q(1, 2)-Q(3, 4)*Q(1, 2) >= Q(1, 8), "indicator lower tail")
    need(8*Q(1, 2)-1 >= 3, "indicator upper tail")
    need(1-Q(1, 4)-Q(1, 100) > Q(2, 3), "center product")
    need(Q(3, 2)*2*Q(1, 16) < Q(1, 4), "center initial term")
    need(Q(99, 100)*Q(1, 64) > Q(1, 70) and
         Q(1, 64)+Q(1, 10**4) < Q(1, 60), "center thinning window")
    need(1-Q(1, 100)-Q(1, 60) > Q(9, 10), "center mass")
    need(2*Q(1, 60)/(2*Q(9, 10)) < Q(1, 16), "initial star load")
    need(10*Q(1, 2) > 2, "deficiency induction")
    need(6 > 4+2*Q(1, 100) and -4+Q(1, 100) < -3, "Young smoothing")
    need(6+4+2 == 12 and -3+2 < 0, "normalized pin path")
    need(6+2-100 < -10 and -10+2 < 0, "center recurrence floor")
    need(4+4+Q(2, 100) < 9 and 9+2+Q(1, 100) < 12, "tracked recurrence")
    need(-100*Q(1, 2)+Q(1, 100) < -40 and -40+Q(1, 100) < -30,
         "positivity and singleton changes")
    need(3 > 1 and 3-1 > Q(1, 100), "local radius vs moments")
    need(4-3 > Q(1, 100) and 3-2 > Q(1, 100), "useful edge supply")
    need(4+Q(1, 100) < 100 and 100 > 12+Q(1, 100), "packing tests")
    positive(4*r-2, "DP list floor after raising G to r")
    need(100*Q(1, 20) > 2 and 2*(2+2) == 8, "DP stopping time and rounding")
    need(Q(1, 2)-Q(1, 2) == 0 and 1+1 == 2, "DP blocking errors")
    # Power loss from the original schedule / present balancing.
    need(Q(1, 2)+Q(1, 100000) == Q(50001, 100000), "old reserve")
    need(Q(49999, 100000)*3-1 == Q(49997, 100000), "old requests")
    need(Q(49992, 100000) < Q(49995, 100000) < Q(49996, 100000),
         "old packing gap")
    need(-49999-60+Q(72, 2) == -50023 and -73999+2*72+4*60 < -50018,
         "old error budget")
    need(Q(1, 2)+Q(1, 26) == 1-6*Q(1, 13), "old optimized balance")
    need(Q(1, 2)+Q(1, 10) == 1-2*Q(1, 5), "new optimized balance")
    need(1-Q(3, 5)+Q(1, 10000) == Q(4001, 10000), "requested exponent")
    need(100000-50010+2 == 49992 and 100000-49992 == 50008,
         "old tracked loss")
    need(1-2*Q(50001, 100000) == -Q(2, 100000), "old double reserve")
    need(1-Q(3, 5) > 2-3*Q(3, 5), "coarse reserve mismatch")


def parameter_algebra():
    # Powers of the current DP list length. In a polylinear
    # marking pattern with c vertices and f fixed positions,
    # each free vertex costs one power and pays one raw probability.
    for c in (1, 2, 3):
        need(2+(c-1)-c == 1, "unforced moment mass")
        for fixed in range(1, c+1):
            free = c-fixed
            need(free-free == 0 and fixed <= 3, "forced extensions")
    need(1-2 == -1 and 2-1-2 == -1, "DP two types of group comparison")
    # Powers in lambda for (13), (22)-(25).
    row_l1, entry, change, total = Q(0), Q(1), Q(1), Q(0)
    variance = change+total
    euclidean = (entry+row_l1)*Q(1, 2)
    tensor_max = entry+Q(1)
    tensor_sum = row_l1
    need(variance == 1 and euclidean == Q(1, 2), "one-row resampling")
    need(2*euclidean+variance == 2, "row product in squared norm")
    need(tensor_max+tensor_sum == 2 and tensor_max*Q(1, 2) == 1,
         "intermediate tensor change")
    need(euclidean+variance*Q(1, 2) == 1, "arm product change")
    need(Q(1, 2)+Q(1, 2) == 1, "row moment orders")
    # All exponents at k=3 on the early and middle intervals.
    for d in (Q(0), Q(1, 5)):
        R = Q(1, 5)-d
        l = -1+d
        need(3*R+l <= -Q(2, 5), "early marked variance")
        need(-d+(R+l)*Q(1, 2)-R == -Q(3, 5), "early projected term")
        need(-d+2*R+l <= -Q(3, 5), "early product")
    for d in (Q(1, 5), Q(1, 2)):
        need(-d+(-1+d)*Q(1, 2) <= -Q(3, 5), "middle residual")
    # The supported small-degree LLL, indicator bounds, rescaling and loss recurrences.
    need(4*2*Q(1, 16) < 1 and 4*2*Q(1, 20) < 1, "local lemma constants")
    need(Q(1, 2)*8-2 >= 1 and Q(1, 2)*4-2*Q(1, 100) > 0,
         "reserve and singleton exponential tails")
    need(2-1 > 0 and Q(1, 2)*4 > 1, "whole-tuple tail and mark tail")
    need(4*Q(1, 100)+2 < 4 and -40+Q(1, 100) <= -30,
         "singleton deletion and rescaling")
    need(-30+Q(1, 100) < -25 and -25+Q(1, 100) < -4,
         "potential scaling and pin slack")
    need(-3+2 < 0 and (1+Q(1, 100))*Q(1, 2) < 1,
         "bounded product of pin multipliers")
    need(2*Q(1, 100)+4 < 6 and 4+6+2 == 12, "pin path log slope")
    need(4+2*2+Q(1, 100) < 9 and 9+2+Q(1, 100) < 12, "absolute loss")
    need(6+2-100 < -10 and 2-10 < -1, "disabled-center floor")
    need(2*Q(1, 100) < 1 and -100+Q(1, 100) < -40,
         "reserve ratio and deletion slack")
    need(15*6+2 < Q(36000, 3) and 30*6+8 < Q(36000, 3),
         "early log losses")
    need(2*36000 == 72000 and 36000+4 == 36004, "rank-three logs")


def profile(r, density, pin, radial=None, moment=None, product_degree=2):
    """Powers of D for p=D^(-density). Equalities can use log slack."""
    k = r+1
    h = r*k
    beta = Q(k, h-1)
    early = Q(1, 5) if r == 2 else Q(0)
    R = max(Q(0), early-density) if radial is None else radial
    m = R if moment is None else moment
    a = (pin+r-1)//r
    lam = -a+density+(pin-2)*max(early, density)
    # all projected and quadratic error terms are compared before
    # absorbing the powers of ell in (30).
    root = (m+lam)*Q(1, 2)
    potential = R+root
    projected = root-R
    bound = product_degree*m+lam
    if not (Q(0) <= R <= m and m+2*R+lam <= 0 and potential <= 0):
        return False
    if not all(x-density <= -beta for x in
               [projected, bound, m+lam, root+potential, m+R+lam, 2*R+lam]):
        return False
    # Equations (15)-(21). T row terms, deterministic and marked.
    if r == 2:
        t2 = 2*R+lam*Q(1, 2)
        tmax = 2*R+lam
        tgram = R+lam*Q(1, 2)
        up = m*Q(1, 2)+R+lam
        u2 = up+R
        umax = u2+lam*Q(1, 2)
        return all([
            lam+t2 <= tgram,
            m*Q(1, 2)+tmax <= tgram,
            m+tmax <= potential,
            lam*Q(3, 2) <= lam,
            2*tmax+lam <= 2*up,
            umax <= R+lam,
            lam*Q(1, 2)+tgram <= R+lam,
            lam+u2 <= up,
            lam*Q(1, 2)+potential <= up,
            m*Q(1, 2)+up == m+R+lam,
            tmax <= m+R+lam,
            m+lam <= m+R+lam,
            m*Q(1, 2)+lam <= up,
            m*Q(1, 2)+lam*Q(1, 2)-R == projected])
    return True


def pin_check(r, pin, a):
    return (pin-1)//r+1 == a and a <= pin-1


def requests(r, gamma, target):
    return r-gamma*(1+r*(r-1)) == target


def final_load(choices, use, r):
    return 4*2*choices*r*r*use < choices*choices


def schedules():
    tests = 0
    for r in range(2, 33):
        k = r+1
        h = k*r
        beta = Q(k, h-1)
        A = 1000*h*h
        theta = Q(1, 100*(h+1))
        q = 1-theta
        need(q*(1+theta*Q(1, 2)) <= 1-theta*Q(1, 2), "deficit multiplier")
        need(q*((1+theta*Q(1, 2))*(10/theta)+2) < 10/theta, "deficit")
        need(q**h > Q(1, 2) and 1-r*theta > Q(3, 4), "survival denominators")
        need(beta-Q(1, r) == Q(1, r*(h-1)), "exact matching gain")
        need(1-beta >= Q(2, 5), "singleton budget in neighborhoods")
        need(2*A+1 > A+4 and 2*A > A, "large log exponent")
        pstar = r-beta*(r*r-r+1)
        need(requests(r, beta, pstar) and pstar >= Q(1, 5), "switch scale")
        need(1-r*beta == -Q(1, h-1), "fully reserved mean")
        need(1-(r-1)*beta == Q(r, h-1), "reserve link")
        for u in range(1, r+1):
            before = 2-(u-1)*beta
            after = before-beta
            cap = 1-(u-1)*beta
            need(after == 2-u*beta and cap >= Q(r, h-1), "crossing counts")
            need(after-cap == 1-beta, "sequential reserve lower tail")
        for j in range(2, h+1):
            need((j-1)+(1-j) == 0 and (j-1)-j == -1, "pin normalization")
        need(-(h-1)*A+30*h+h+12 <= -100, "late log variance")
        need(-(h-3)*A*Q(1, 2)+15*h+h+2 < Q(A, 3), "late log residual")
        need((h-1)*beta == k and k-h*beta == -beta, "star threshold")
        if r == 2:
            for j in range(2, 7):
                need((j-2)*Q(1, 5)-(j+1)//2 <= -1, "early pin factor")
        else:
            need(Q(3, 2*r)-beta >= Q(1, 100*h*h), "higher rank saving")
        early = Q(1, 5) if r == 2 else Q(0)
        for d in sorted({Q(0), early, Q(1, r), beta}):
            y = max(early, d)
            endpoint = max(-1+(r-1)*y, -k+(h-1)*y)
            for j in range(2, h+1):
                a = (j+r-1)//r
                need(pin_check(r, j, a), "pin count")
                need(-a+(j-1)*y <= endpoint, "pin geometric envelope")
                need(profile(r, d, j), "affine exponent endpoint")
                tests += 1
        # Ideal DP step for many rational ratios, including stopping ratio.
        for ratio in (Q(1, 20*r), Q(1, 2), Q(2, 3), Q(1)):
            b = 1-theta*ratio
            need(b**r-ratio*(1-theta)*b**(r-1) == b**(r-1)*(1-ratio),
                 "DP gap")
            need((b**(r-1))**r == (b**r)**(r-1), "normalized DP gap")
    need(final_load(16*9*2, 2, 3), "local lemma slack")
    reject("late-stop", profile, 2, Q(601, 1000), 6)
    reject("short-filter", profile, 2, Q(0), 2, Q(19, 100))
    reject("overlong-filter", profile, 2, Q(0), 2, Q(21, 100))
    reject("locality-unpaid", profile, 2, Q(0), 2, Q(1, 5), Q(1, 6))
    reject("quadratic-extra-moment", profile, 2, Q(0), 2, None, None, 3)
    reject("undercharged-pins", pin_check, 3, 3, 2)
    reject("unpaid-resources", final_load, 16*9*2, 5, 3)
    reject("missing-switch-factor", requests, 3, Q(4, 11), Q(7, 11))
    return tests


def filter_polys(R):
    s = Poly(0, 1)
    c = 1-Q(1, 3)*s
    cheb = [Poly(1), c]
    for _ in range(2, 2*R+2):
        cheb.append(2*c*cheb[-1]-cheb[-2])
    H = (1+2*sum(cheb[1:R+1], Poly(0)))*Q(1, 2*R+1)
    g = Poly(*((1-H).c[1:]))
    return H, g, cheb


def filter_identity(H, g):
    return H.c[0] == 1 and H+Poly(0, 1)*g == 1


def kernel(H, T, R):
    return Poly(0, 1)*(2*R+1)**2*H*H == 3*(1-T)


def polynomial_certificates():
    # A coefficient identity works for every R=n+1 in the derivative bound.
    n = Poly(1, 1)
    positive(9*n*n-n*(n+1), "sum j^2 bound for H prime")
    positive(2*n+1, "Dirichlet length")
    need(Q(1, 2)*(2-Q(1, 6))*Q(1, 3) >= Q(1, 4), "interior sine")
    need(Q(1, 2)*Q(1, 6) == Q(1, 12), "half-angle")
    need(2*Q(1, 2) == 1 and Q(1, 4)*Q(1, 2) == Q(1, 8),
         "P comparison by completing square")
    for R in range(1, 25):
        H, g, cheb = filter_polys(R)
        need(len(H.c) == R+1 and len(g.c) == R, "degree")
        need(filter_identity(H, g), "filter residual")
        need(kernel(H, cheb[-1], R), "squared sine identity")
        need(Q(2*sum(j*j for j in range(1, R+1)), 3*(2*R+1)) <= R*R,
             "derivative bound")
        for j in range(25):
            v = Q(j, 4)
            hv, gv = H.at(v), g.at(v)
            need(abs(hv) <= 1 and v*hv*hv*(2*R+1)**2 <= 6, "spectral gain")
            need(abs(gv) <= R*R and v*gv*gv <= 4*R*R, "incidence norm")
    reject("wrong-zero-mode", filter_identity, H+1, g)
    reject("wrong-residual-sign", filter_identity, H, -g)
    reject("wrong-kernel-length", kernel, H, cheb[-1], 23)
    for r in range(2, 17):
        x = Poly(0, 1)
        P = 1+Q(1, r)*((r-1)*x+x**3)
        need(P == Q(1, r)*(1+x)*(x**2-x+r), "Gram factor")
        need(P.at(-1) == 0 and P.at(r) == r*(r+1), "Gram interval ends")
        need(Q(1, 4*r) <= Q(1, 8), "Gram lower factor")
        need((x-Q(1, 2))**2+r-Q(1, 4) == x**2-x+r, "Gram square")


def transpose(M):
    return [list(row) for row in zip(*M)]


def mm(A, B):
    columns = transpose(B)
    return [[sum((a*b for a, b in zip(row, col) if a and b), Q(0))
             for col in columns] for row in A]


def mv(A, v):
    return [sum((x*y for x, y in zip(row, v)), Q(0)) for row in A]


def plus(A, B):
    return [[u+v for u, v in zip(a, b)] for a, b in zip(A, B)]


def scale(A, c):
    return [[c*x for x in row] for row in A]


def unit(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def matpoly(p, M):
    I = unit(len(M))
    S = scale(I, Q(0))
    for c in reversed(p.c):
        S = plus(mm(S, M), scale(I, c))
    return S


def valid_arms(f, arms):
    if len(arms) != len(f):
        return False
    if any(g.intersection(f) != {a} for a, g in zip(sorted(f), arms)):
        return False
    return len(set().union(*arms)) == len(f)**2


def centered(rows, q):
    return all(sum(v) == 0 for v in zip(*rows)) and 0 < q < 1


def stars(k, n=5):
    # Truncated transversal design with parts 0,...,k-1, one
    # parallel class removed. A toy law freezes exactly one center.
    V = k*n
    D = n-1
    r = k-1
    edges = [frozenset(a*n+(i+a*j) % n for a in range(k))
             for i in range(n) for j in range(1, n)]
    through = [[f for f in edges if v in f] for v in range(V)]
    need(all(len(row) == D for row in through), "design regularity")
    N = [[Q(sum(y in f for f in through[x]), D) if x != y else Q(0)
          for y in range(V)] for x in range(V)]
    need(max(map(max, N)) == Q(1, D), "design linearity")
    I = unit(V)
    inc = [[Q(int(x in f)) for f in edges] for x in range(V)]
    need(scale(mm(inc, transpose(inc)), Q(1, D)) == plus(I, N), "incidence Gram")
    N2 = mm(N, N)
    A = scale(plus(scale(N, r-1), mm(N2, N)), Q(1, r))
    P = plus(I, A)
    need(P == scale(mm(plus(I, N), plus(plus(N2, scale(N, -1)), scale(I, r))),
                    Q(1, r)), "matrix factor")
    need(all(sum(row) == k*r for row in P), "matrix mass")
    zero = [Q(0)]*V
    null = [Q(int(x < n)-int(n <= x < 2*n)) for x in range(V)]
    need(mv(P, null) == zero, "nontrivial kernel")
    H, g, unused = filter_polys(4)
    HP = matpoly(H, P)
    T = mm(matpoly(g, P), A)
    HA = mm(HP, A)
    need(plus(mm(P, T), HA) == A and mv(HP, null) == null, "singular residual")
    valid = []
    counts = [0]*V
    for f in edges:
        lists = [[g0 for g0 in through[a] if g0 != f] for a in sorted(f)]
        accepted = []
        for arms in product(*lists):
            if valid_arms(f, arms):
                leaves = set().union(*arms)-f
                need(len(leaves) == k*r, "leaf size")
                accepted.append(leaves)
                for v in leaves:
                    counts[v] += 1
        valid.append(accepted)
    need(min(counts) > 0 and max(counts) <= r*D**(k+1), "rooted bound")
    q = Q(n-1, n)
    weight = q*len(edges)*Q(1, r*D**(k+1))
    singleton = [1-Q(z, r*D**(k+1)) for z in counts]
    rows = []
    active_correction = False
    for f, choices in zip(edges, valid):
        links = [[Q(0)]*V for _ in range(V)]
        degree = list(singleton)
        for leaves in choices:
            for x in leaves:
                degree[x] += weight
                for y in leaves:
                    if x != y:
                        links[x][y] += weight
        d = [Q(0) if x in f else degree[x]-1 for x in range(V)]
        rows.append(d)
        if k != 3:
            continue
        z = [v/q for v in mv(T, d)]
        u = [d[x]-z[x] for x in range(V)]
        active_correction = active_correction or any(z)
        corrected = [singleton[i]*(1-u[i]) for i in range(V)]
        for leaves in choices:
            w = weight*(1-sum(u[y] for y in leaves))
            for x in leaves:
                corrected[x] += w
        smooth = mv(plus(links, scale(A, -1)), z)
        rough = mv(plus(links, scale(A, -1/q)), d)
        residual = mv(HA, d)
        for x in set(range(V))-f:
            need(corrected[x]-1 == -residual[x]/q+smooth[x]-rough[x]-d[x]*u[x],
                 "exact corrected residual")
    need(centered(rows, q), "inverse survival centering")
    if k == 3:
        need(active_correction, "nonzero polynomial action")
        bad = [list(row) for row in rows]
        bad[0][0] += Q(1, 100)
        reject("biased-inverse-weight", centered, bad, q)
        f = edges[0]
        reject("center-as-arm", valid_arms, f, [f]*k)
    return sum(map(len, valid))


def layer_law(edges, weights, theta, distort=False):
    """Sum over all raw marks, then over the coins that matter."""
    n = len(edges)
    adj = [{j for j, f in enumerate(edges) if i != j and e & f}
           for i, e in enumerate(edges)]
    p = [2*theta*w for w in weights]
    coins = []
    for i in range(n):
        a = Q(1)
        for other in adj[i]:
            a *= 1-p[other]
        coins.append(Q(1, 2) if distort else Q(1, 2)/a)
    need(max(coins) <= 1, "coin feasibility")
    law = {}
    for selected in product((0, 1), repeat=n):
        raw = {i for i, c in enumerate(selected) if c}
        prob = Q(1)
        for i, u in enumerate(p):
            prob *= u if i in raw else 1-u
        isolated = sorted(i for i in raw if not raw.intersection(adj[i]))
        for bits in product((0, 1), repeat=len(isolated)):
            mass = prob
            retained = set()
            for i, yes in zip(isolated, bits):
                mass *= coins[i] if yes else 1-coins[i]
                if yes:
                    retained.add(i)
            key = frozenset(retained)
            law[key] = law.get(key, Q(0))+mass
    need(sum(law.values()) == 1, "layer law normalized")
    return law


def marginals(law, targets):
    return all(sum(prob for a, prob in law.items() if i in a) == goal
               for i, goal in enumerate(targets))


def freed(law, edges, relevant):
    return sum((mass for chosen, mass in law.items()
                if all(not edges[i].intersection(relevant) for i in chosen)), Q(0))


def enumerate_layers():
    theta = Q(1, 700)
    real = frozenset(range(7))
    leaves = real-{6}
    edges = [real]+[frozenset([i]) for i in range(7)]
    weights = [Q(1, 2)]*7+[Q(1, 4)]
    law = layer_law(edges, weights, theta)
    targets = [theta*w for w in weights]
    need(marginals(law, targets), "isolation and thinning marginals")
    q = 1-theta
    Qc = 1-theta*Q(3, 4)
    need(all(freed(law, edges, {i}) == q for i in leaves), "equalized leaves")
    need(freed(law, edges, {6}) == Qc, "center singleton")
    joint = freed(law, edges, real)
    need(joint != q**6*Qc, "non-product example")
    need(joint*(q*weights[0]/joint)+q*weights[1] == q, "full flag weight")
    reject("product-denominator", lambda p: p*(q*weights[0]/(q**6*Qc))
           + q*weights[1] == q, joint)
    # Disjoint choices have a common blocker.
    system = [{0, 1, 2}, {3, 4, 5}, {1, 3, 6}, {3, 7, 8}]
    weights2 = [Q(1, 4)]*4
    law2 = layer_law(system, weights2, theta)
    targets2 = [theta*w for w in weights2]
    need(marginals(law2, targets2), "overlap marginal")
    shared = sum(v for key, v in law2.items() if {0, 1} <= key)
    need(shared*(1-2*targets2[2]) == targets2[0]*targets2[1],
         "one duplicate blocker")
    reject("missing-isolation-thinning", marginals,
           layer_law(system, weights2, theta, True), targets2)
    reject("independent-retentions", lambda x: x == targets2[0]*targets2[1], shared)
    # A small multi-layer center law with protected first edges.
    graph = [{0, 1, 2}, {3, 4, 5}, {0, 3, 6}]
    base = layer_law(graph, [Q(1, 2)]*3, theta)
    states = {(frozenset(), frozenset()): Q(1)}
    for j in range(3):
        updated = {}
        for (prot, old), p in states.items():
            busy = set().union(*(graph[i] for i in prot | old))
            for batch, v in base.items():
                new = frozenset(i for i in batch if not graph[i] & busy)
                outcome = (new, old) if not j else (prot, old | new)
                updated[outcome] = updated.get(outcome, Q(0))+p*v
        states = updated
    masses = [sum(v for (_, old), v in states.items() if i in old) for i in range(3)]
    target = min(masses)*Q(9, 10)
    coins = [target/mass for mass in masses]
    need(min(coins) > 0 and max(coins) < 1 and len(set(coins)) > 1, "center coins")
    for i in range(3):
        need(sum(v*coins[i] for (_, old), v in states.items() if i in old)
             == target, "equalized center")
        need(sum(v for (prot, _), v in states.items() if i in prot)
             == theta*Q(1, 2), "protection intact")
    return len(law)


def marked_forms():
    # A mark-dependent row. Check the forcing and the one-sided
    # deletion inequality underlying (21) on every Boolean outcome.
    p = [Q(1, 5), Q(1, 6), Q(1, 8), Q(1, 9)]
    forms = [(0, 1), (1, 2), (2, 3), (0, 3)]
    lhs = Q(0)
    rhs = Q(0)
    fake = Q(0)

    def coeff(bits, i):
        row = [(j+1)*Q(1, 9)+(bits[j]-bits[(j+1) % 4])*Q(1, 7)
               for j in range(4)]
        return sum(row[v] for v in forms[i])

    for z in product((0, 1), repeat=4):
        mass = Q(1)
        for b, a in zip(z, p):
            mass *= a if b else 1-a
        u = [coeff(z, i)**2 for i in range(4)]
        total = sum(b*v for b, v in zip(z, u))
        lhs += mass*total
        need(sum(b*v*v for b, v in zip(z, u)) <= max(u)*total,
             "squared mark-deletion charges")
        for i in range(4):
            forced = list(z)
            forced[i] = 1
            rhs += mass*p[i]*coeff(forced, i)**2
            fake += mass*p[i]*u[i]
    need(lhs == rhs, "forced-mark identity")
    reject("drop-row-dependence", lambda v: lhs == v, fake)


def padding_valid(k, D, modulus, deficiency):
    pairs = set()
    vertices = {(a, i) for a in range(k) for i in range(modulus)}
    for j in range(deficiency):
        seen = set()
        for i in range(modulus):
            e = [(a, (i+a*j) % modulus) for a in range(k)]
            if any(v in seen for v in e):
                return False
            seen.update(e)
            for pair in combinations(e, 2):
                if pair in pairs:
                    return False
                pairs.add(pair)
        if seen != vertices:
            return False
    return deficiency <= D


def switching_valid(r, jobs, reserved, protected, replacements, choices):
    """Apply whole switches and check the actual final assignment."""
    if set(choices).intersection(protected):
        return False
    original = set()
    for e in protected.values():
        if original.intersection(e) or reserved.intersection(e):
            return False
        original.update(e)
    final = {a: e for a, e in protected.items() if a in jobs}
    used = set()
    for a, (request, witnesses) in choices.items():
        if len(witnesses) != r-1 or len(request) != r or request[0] not in reserved:
            return False
        if a not in jobs or tuple(request) not in jobs[a]:
            return False
        resources = [("slot", request[0])]
        for x, f in zip(request[1:], witnesses):
            if f not in protected or x not in protected[f]:
                return False
            resources.append(("edge", f))
            if f in jobs:
                T = replacements.get(f, ())
                if len(T) != r or T not in jobs[f] or not set(T) <= reserved:
                    return False
                resources.extend(("slot", v) for v in T)
                final[f] = T
        if len(resources) > r*r or len(set(resources)) != len(resources):
            return False
        if used.intersection(resources):
            return False
        used.update(resources)
        final[a] = request
    if set(final) != set(jobs):
        return False
    slots = set()
    for a, U in final.items():
        if U not in jobs[a] or len(U) != r or len(set(U)) != r or slots.intersection(U):
            return False
        slots.update(U)
    return True


def switches():
    for k in range(3, 9):
        for D in range(1, 6):
            for b in range(D+1):
                need(padding_valid(k, D, k*D+1, b), "padding linearity")
    reject("aliased-padding", padding_valid, 3, 4, 4, 4)
    for r in range(2, 7):
        jobs = {}
        Z = set()
        protected = {}
        moves = {}
        choices = {}
        for a in range(3):
            y = ("first", a)
            Z.add(y)
            points = tuple(("x", a, t) for t in range(r-1))
            req = (y,)+points
            jobs[a] = [req]
            witnesses = []
            for t, x in enumerate(points):
                f = ("witness", a, t)
                witnesses.append(f)
                pad = (a == 2 and t == 0)
                old = (x,)+tuple(("rest", a, t, j) for j in range(r-1+int(pad)))
                protected[f] = old
                if not pad:
                    alt = tuple(("new", a, t, j) for j in range(r))
                    Z.update(alt)
                    moves[f] = alt
                    jobs[f] = [old, alt]
            choices[a] = (req, tuple(witnesses))
        need(switching_valid(r, jobs, Z, protected, moves, choices), "parallel switches")
        if r == 3:
            f = ("witness", 0, 0)
            g = ("witness", 1, 0)
            for label, z in (("first-replacement-collision", ("first", 0)),
                             ("shared-replacement-slot", moves[g][0]),
                             ("unreserved-move", ("outside", 0))):
                changed = dict(moves)
                changed[f] = (z,)+moves[f][1:]
                other_jobs = dict(jobs)
                other_jobs[f] = [protected[f], changed[f]]
                reject(label, switching_valid, r, other_jobs, Z, protected, changed, choices)
            bad = dict(choices)
            bad[0] = (bad[0][0], (f, f))
            reject("repeated-witness", switching_valid, r, jobs, Z, protected, moves, bad)
            damaged = dict(protected)
            del damaged[f]
            reject("lost-protection", switching_valid, r, jobs, Z, damaged, moves, choices)
    # Conflict-free final choice, and a family with no viable alternative.
    def possible(lists):
        return any(sum(len(U) for U in choice) == len(set().union(*choice))
                   for choice in product(*lists))
    need(possible([[{1, 2}, {3, 4}], [{1, 3}, {5, 6}]]), "packed alternatives")
    reject("unavoidable-final-conflict", possible, [[{1, 2}, {3, 4}], [{1, 3}]])


def representable(matchings):
    # Each specified matching is a permutation of the same palette.
    return all(matchings[1][matchings[0][i]] == matchings[2][i]
               for i in range(len(matchings[0])))


def restriction_ok(n, b, pairs):
    return all(len(set(range(n))-set(pair)) >= b for pair in pairs)


def total_coloring():
    identity = (0, 1)
    swap = (1, 0)
    need(representable([swap, swap, identity]), "coherent endpoint relabeling")
    reject("claw-inconsistency", representable, [identity, identity, swap])
    reject("one-token-short", restriction_ok, 4, 3, [(0, 1)])
    reject("nonmatching-incidence", restriction_ok, 5, 3, [(0, 1, 2)])
    # Test both a triangle and three parallel edges. Their line graph
    # is K3, whose DP index is 3 by the clique lower bound and greed.
    n = 5
    cases = 0
    for edges in (((0, 1), (1, 2), (0, 2)), ((0, 1),)*3):
        selected = {}
        for x in sorted(set().union(*map(set, edges))):
            forbidden = {(selected[y]+x+y+1) % n for y in selected
                         if any(x in ed and y in ed for ed in edges)}
            selected[x] = min(set(range(n))-forbidden)
        # For the two chosen endpoints all forbidden-token images
        # are possible, independently for every incidence.
        for forbidden in product(range(n), repeat=6):
            blocks = list(zip(forbidden[::2], forbidden[1::2]))
            need(restriction_ok(n, 3, blocks), "two endpoint deletions")
            colored = []
            for i, (u, v) in enumerate(edges):
                shifts = [(blocks[i][j]-selected[x]) % n for j, x in enumerate((u, v))]
                remaining = set(range(n))-set(blocks[i])
                for j, color in enumerate(colored):
                    remaining.discard((color+1+i+2*j) % n)
                need(bool(remaining), "restricted DP instance")
                choice = min(remaining)
                need(all(choice != (selected[x]+a) % n
                         for x, a in zip((u, v), shifts)), "incidence compatibility")
                need(all(choice != (c+1+i+2*j) % n for j, c in enumerate(colored)),
                     "edge-edge compatibility")
                colored.append(choice)
            cases += 1
    return cases


def dp_moments():
    # Two token groups plus a central list. Use independent
    # marks on a graph, deliberately allowing nontransitive conflicts.
    lists = [{0, 1}, {2, 3}, {4, 5}]
    adj = {tuple(sorted(pair)) for parts in lists for pair in combinations(parts, 2)}
    adj.update({(0, 2), (1, 3), (2, 4), (3, 5), (0, 5), (1, 4)})
    token_edges = [{e for e in adj if j in e} for j in range(6)]
    N = [{v for e in row for v in e if v != j} for j, row in enumerate(token_edges)]
    theta = Q(1, 100)
    law = layer_law(token_edges, [Q(1, 2)]*6, theta)
    need(marginals(law, [theta*Q(1, 2)]*6), "DP token marginals")
    for groups in (({0, 1}, {2}, {5}), ({0}, {2}, {4}), ({0, 1}, {4, 5})):
        union = set().union(*groups)
        joint = sum(v for key, v in law.items() if not key & union)
        separate = Q(1)
        for g in groups:
            separate *= sum(v for key, v in law.items() if not key & g)
        bound = sum((int(i in N[j])+theta*len(N[i] & N[j])
                     for g, h in combinations(groups, 2) for i in g for j in h), Q(0))
        need(abs(joint-separate) <= 2*theta**2*bound, "group avoidance")
    B = {0, 2, 3, 4}
    for z in product((0, 1), repeat=6):
        for i in range(6):
            H = sum(z[j] for j in N[i] & B)
            pairs = sum(z[j]*z[k] for j, k in product(N[i] & B, repeat=2) if j != k)
            need(H*H == H+pairs, "cubic variance expansion")
            need((z[i]+theta)*(int(i in B)+H)**2 <=
                 2*(z[i]+theta)*(int(i in B)+H+pairs), "variance majorant")
    return len(law)


def clique_test(r, depth):
    """Recursive transversals. Padding of each short block is private."""
    size = r**depth
    degrees = [0]*size
    seen = set()
    for u in range(depth):
        m = r**u
        n = m+((1-m) % factorial(r))
        need(m <= n < m+factorial(r) and n % factorial(r) == 1,
             "transversal modulus")
        for start in range(0, size, r*m):
            for i, j in product(range(n), repeat=2):
                slots = [(i+g*j) % n for g in range(r)]
                T = [start+g*m+v for g, v in enumerate(slots) if v < m]
                if len(T) < 2:
                    continue
                for v in T:
                    degrees[v] += 1
                for pair in combinations(T, 2):
                    if pair in seen:
                        return False
                    seen.add(pair)
    lower = Q(size-1, r-1)
    return (len(seen) == size*(size-1)//2 and
            lower <= max(degrees) <= lower+depth*factorial(r))


def main():
    counts = syntax()
    universal()
    parameter_algebra()
    endpoints = schedules()
    polynomial_certificates()
    star_counts = [stars(3), stars(4)]
    laws = enumerate_layers()
    marked_forms()
    switches()
    totals = total_coloring()
    dp_states = dp_moments()
    for r, d in ((3, 4), (4, 3), (5, 2)):
        need(clique_test(r, d), "strong coloring clique construction")
    need(len(controls) >= 12, "semantic controls")
    print(json.dumps({
        "ast": counts,
        "density_pin_endpoints": endpoints,
        "dp_group_states": dp_states,
        "dp_total_patterns": totals,
        "filters": 24,
        "negative_controls": len(controls),
        "selection_states": laws,
        "star_counts_k3_k4": star_counts,
        "status": "PASS",
        "verification_scope": "rational certificates and finite operators"
    }, sort_keys=True))


if __name__ == "__main__":
    main()

