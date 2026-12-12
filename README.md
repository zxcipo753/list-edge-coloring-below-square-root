# One-third-power list edge coloring, uniform hypergraph matchings, and higher-rank chromatic indices

**Peiwei Wu and Qian Peng**  
[Correspondence to Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · December 12, 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Repository](https://github.com/zxcipo753/list-edge-coloring-below-square-root)

Write $X=\log D$ with natural logarithms. Ranks are fixed, $D$ is sufficiently large, and degrees count labeled edge occurrences. All size thresholds are independent of the numbers of vertices, jobs and colors.

## I. Disjoint pairs, graph lists and triple matchings

For $1\le\mu\le X$, put

$$
k=D+\lceil16D^{1/3}X^{2000000}\rceil .
$$

- **Disjoint representatives.** Each job offers at least $k$ pairwise disjoint pairs. If each slot occurs at most $D$ times and each pair at most $\mu$ times, one can choose one pair per job with all choices disjoint.
- **Graph coloring.** A loopless multigraph with maximum degree at most $D$ and multiplicity at most $\mu$ satisfies $\chi'_\ell\le k$ and $\chi''_\ell\le k+2$.
- **Full rainbow matching.** A proper edge coloring of such a multigraph with at least $k$ edges of every color admits a matching using each color exactly once.

These three conclusions extend by compactness to infinite locally finite systems. In a finite $D$-regular triple system on $N$ vertices with pair degrees at most $\mu$, there is a matching whose uncovered set $U$ satisfies

$$
\max_v m_U(v)\le D^{1/3}X^{1000005},\qquad
|U|\le \frac N2D^{-2/3}X^{1000005},\qquad
m_U(v)=\sum_{x\in U\setminus\{v\}}d_2(v,x).
$$

Here $d_2(v,x)$ counts edges through both points. For maximum degree at most $D$, the global bound has an additional term $O(D^{-1}\sum_x(D-\deg x))$.

A path of $t$ frozen triples is replaced by $2t+1$ triples using $3t+3$ free leaves. Folding each center to a single position gives an incidence tree. Closing any two prescribed positions of an inserted triple to its third controls how many options can share those positions. Each selection step uses $\lceil X\rceil$ rounds of incidence correction centered on the actual availability of each option. Two protected assignments release the slots for an uncovered job.

For each integer $1\le t\le\lceil X/\log X\rceil$ the same bounds hold with $1/3,2/3$ replaced by

$$
\alpha_t=\frac{t+1}{3t+2},\qquad b_t=\frac{2t+1}{3t+2}.
$$

At $t=1667$, $\alpha_t=1668/5003<3334/10000$, so $D+\lceil16D^{3334/10000}\rceil$ eventually suffices for pairs. The logarithmic powers are unoptimized.

### What the high-girth barrier covers

Fix a matching and independently flag initially free points with probability $p$. Condition on the flag at a specified root. Allow any number of waves, changes of centers and temporary releases. The final matching must cover the root and all initially matched points, using only flagged new points. Cancel common triples and join old and new triples once per shared point. If the root component has at most $g$ triples and incidence girth exceeds $2g$, the probability of any successful history is at most

$$
\sum_{t\ge0} C^{t+1}D^{2t+1}p^{3t+2}
=\frac{CDp^2}{1-CD^2p^3}\qquad(CD^2p^3<1).
$$

This tends to zero for $p=o(D^{-2/3})$. The union of $D^{o(1)}$ independent layers of density $D^{-3/4}$ still satisfies this condition.

A tree component with $s$ new triples, $x$ permanently released points and $y$ newly covered points satisfies $2(y-1)=3s+1-x$. At $p=D^{-\beta}$ with $\beta>2/3$, a nonnegative rooted first-moment power requires $x\ge1+(3-2/\beta)s$. For fixed $t\ge2$, finite high-girth regular linear examples admit single augmentations with $s=t+1$ and $x=t$ with probability tending to one when $2/3<\beta<(t+1)/(t+2)$.

A separate tree construction blocks repair of one uncolored edge inside any prescribed radius with fixed boundary colors and common lists of size $D+r$ for $0\le r\le D-2$. The paper also identifies the power limitations of the degree error and two-donor supply estimates. These obstructions leave the optimal unrestricted matching deficit and list surplus open.

## II. Variable pair degrees and higher ranks

Write $d=D/L$ for a pair-degree bound $L\ge1$. For $L\le D^{1-\gamma}$ with fixed $0<\gamma\le1$, use $k$ for uniformity and put

$$
P_3=d^{-103/200},\qquad
P_k=d^{-(k-1)/(k(k-2))}(\log(2D))^{256}\quad(k\ge4).
$$

In a $D$-regular system a single matching gives $|U|=O_{k,\gamma}(NP_k)$ and $\max_v m_U(v)=O_{k,\gamma}(DP_k)$ without any growth condition relating $N$ and $D$. For maximum degree at most $D$, the global estimate again includes the degree deficit term.

For $r\ge3$, set $a=r/(r^2-1)$. If $L\le D^\xi$ for fixed $0\le\xi<1/r^2$, the following list size suffices for disjoint choices of $r$-sets and for list edge coloring in rank at most $r$.

$$
B_r(D,L)=D+\lceil16rD\,d^{-a}X^{260}\rceil .
$$

The entries at each job are pairwise disjoint, each slot has load at most $D$, and **each slot pair** has load at most $L$.

At fixed pair bound $\mu$, closing prescribed positions gives the sharper bounds

$$
|U|=O_{r,\mu}(ND^{-a}X^{96}),\qquad
\max_v m_U(v)=O_{r,\mu}(D^{1-a}X^{96})
$$

in regular uniformity $r+1$ and list size $D+\lceil16rD^{1-a}X^{112}\rceil$ in rank $r$. Thus the triple list surplus is $O_\mu(D^{5/8}X^{112})$.

## III. Correspondence covers and total coloring

For arbitrary correspondence covers on the simple line graph, fixed rank $r\ge2$ and fixed pair bound $\mu$,

$$
\chi'_{\mathrm{DP}}\le D+\lceil C^4D^{1-1/r}X^{3/r}\rceil,\qquad C=C(r,\mu).
$$

The logarithmic exponent is $3/2$ for graphs. Coloring vertices first adds at most two tokens to the graph edge bound. For $r$-uniform hypergraphs weak total coloring costs at most $r$ additional tokens in either model. For $r\ge3$ at fixed pair bound both strong total indices are at most $(r-1)D+1$. Steiner systems attain equality along infinite sequences, including affine lines over $\mathbb F_3$ for triples.

## Comparisons

The entries compare additive surpluses or uncovered fractions. The paper gives full hypotheses and references.

| Problem | Earlier bound or scope | Present bound |
| --- | --- | --- |
| Graph lists | [Molloy–Reed](https://www.cs.toronto.edu/~molloy/webpapers/edgelist2.ps) give $O_\mu(\sqrt D\log^4D)$ at fixed multiplicity. Molloy announced power $2/5$ for graphs at [UCSD](https://www.math.ucsd.edu/seminar/improved-bound-list-colouring-conjecture) and [RSA](https://www.dmg.tuwien.ac.at/rsa2025/). | Power $1/3$ with $X^{2000000}$ for $\mu\le X$ |
| One full rainbow matching | [Gould–Kelly, Theorem 1.6](https://arxiv.org/abs/2511.11375) give scale $DB^{-1+\varepsilon}X^A$ with $B=\sqrt{D/\mu}$ here. | The same threshold as for graph lists |
| Regular triples | [Alon–Kim–Spencer](https://math.nyu.edu/~spencer/papers/alonkimjs.pdf) give $O(D^{-1/2}X^{3/2})$ for linear systems. | At most $\tfrac12D^{-2/3}X^{1000005}$ for $\mu\le X$ |
| Regular $k\ge4$ | [Kang–Kühn–Methuku–Osthus, Theorem 1.4](https://doi.org/10.1112/jlms.12792) improve $1/(k-1)$ by $\eta<(k-3)/((k-1)(k^3-2k^2-k+4))$ assuming $D\ge\exp((\log N)^\rho)$ for fixed $0<\rho<1$. | Gain $1/((k-1)k(k-2))$ in the exponent of $d$ before logs, uniform in $N$ |
| Triple lists at fixed pair degree | Molloy–Reed give power $2/3$. [Gould–Kelly, Theorem 1.7](https://arxiv.org/abs/2511.11375) cap the rank-three parameter at $D^{1/3}$. | Power $5/8$ with $X^{112}$ |
| DP edges | [Peng–Wu](https://doi.org/10.5281/zenodo.25016112) give power $1-1/r$ with logarithmic exponent $5/2$ for linear systems. | Same power with logarithmic exponent $3/r$ and fixed bounded pair degree |

## Files

| File | Contents |
| --- | --- |
| `main.tex` | Theorems, analytic proofs, finite-check scope and references |
| `verify_all.py` | Standard-library runner for all four programs |
| `verify_one_third.py` | Growing paths, pin closure, correction identities, barrier examples and fixed-pair estimates |
| `verify_allk_allr_aks.py` | Variable pair degrees, paths, selection, deficiency and list instances |
| `verify_dp_and_total.py` | Correspondence groups, total coloring and additional operator examples |
| `verify_sub_two_fifths.py` | Separate checks for the two-center case $t=2$ |
| `README.md` | Results, comparisons and reproduction |
| `CITATION.cff` | Citation and contact metadata |
| `.zenodo.json` | Preprint deposit metadata |

## Reproducing the finite checks

Run both commands from the repository root with Python 3 and its standard library.

~~~sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_all.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_all.py
~~~

The runner uses the current interpreter and optimization level. Both commands print the same four status lines followed by `PASS`. For detailed output, replace `verify_all.py` with any individual program in the table.

The one-third program checks 2,785 exponent levels, 28,543 closed pin sets, 406,566 pin additions, 24 Gram and filter cases, a resampling trace identity, repeated corrections with and without deterministic bias, and finite switch and coloring examples. Its 38 semantic negative controls must fail their designated checks. Its AST counts are `0/0/0/0` for assertions, floating or complex literals, true division and prohibited calls or imports.

The remaining programs report 31, 27 and 29 negative controls for the higher-rank, correspondence and two-center checks respectively. The manuscript describes the tested instances. The concentration, locality, induction and asymptotic existence proofs are analytic.
