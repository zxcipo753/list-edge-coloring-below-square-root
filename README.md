# Sub-two-fifths list edge coloring, uniform hypergraph matchings, and higher-rank chromatic indices

**Peiwei Wu and Qian Peng**  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · December 12, 2026

[Preprint PDF](main.pdf) · [Manuscript source](main.tex) · [Repository](https://github.com/zxcipo753/list-edge-coloring-below-square-root)

All ranks are fixed. Degrees and pair degrees count labeled occurrences. The bounds hold for sufficiently large $D$ with no restriction on the number of vertices, jobs or colors. Logarithms are natural.

## I. Disjoint pairs, graph lists and regular triples

Set

$$
B_2(D)=D+\lceil16D^{3/8}(\log D)^{1024}\rceil
\le D+\lceil16D^{3751/10000}\rceil .
$$

If every job offers at least $B_2(D)$ pairwise disjoint pairs, every slot occurs at most $D$ times and each pair at most $\mu$ times, one may choose mutually disjoint representatives. This holds uniformly for $1\le\mu\le\log D$.

- For loopless multigraphs of maximum degree at most $D$ and multiplicity at most $\mu$, the list chromatic index is at most $B_2(D)$.
- In a proper edge coloring, color classes of at least that size guarantee one full rainbow matching. Both choice formulations extend to infinite locally finite families by compactness.
- For a $D$-regular triple system on $N$ vertices with pair degrees at most $\mu$, a matching leaves a set $U$ satisfying

$$
\max_v\sum_{x\in U\setminus\{v\}}\deg(v,x)\le D^{3/8}(\log D)^{896},
\qquad |U|\le \frac N2D^{-5/8}(\log D)^{896}.
$$

A bridge and four arms replace two frozen triples and cover nine free leaves. The rooted count has scale $D^5p^8$ at density $p$. The proof centers a polynomial potential on each available option, estimates the resulting product in a weighted Euclidean norm and corrects the degrees a second time. Two protected assignments can release the slots needed by an uncovered job.

## II. Paths, variable pair degrees and higher-rank lists

Let $L\ge1$ bound pair degrees and write $d=D/L$. For $L\le D^{1-\gamma}$ with fixed $0<\gamma\le1$, put

$$
P_3=d^{-103/200},\qquad
P_k=d^{-(k-1)/(k(k-2))}(\log(2D))^{256}\quad(k\ge4).
$$

In a regular $k$-uniform system the uncovered count is $O_{k,\gamma}(NP_k)$ and the uncovered pair-degree mass at every vertex is $O_{k,\gamma}(DP_k)$ simultaneously. For maximum degree at most $D$, the global count has the additional term $O_{k,\gamma}(D^{-1}\sum_x(D-\deg x))$. An affine example shows why this term is needed.

For $r\ge3$ and $L\le D^\xi$ with fixed $0\le\xi<1/r^2$, the threshold for disjoint choices from lists of pairwise disjoint $r$-sets is

$$
B_r(D,L)=D+\lceil16rD\,d^{-r/(r^2-1)}(\log D)^{260}\rceil .
$$

The load bound $D$ applies to each slot and $L$ to **each slot pair**. The same expression bounds the list chromatic index in rank at most $r$. For triples with fixed $L$ the surplus is $O_L(D^{5/8}(\log D)^{260})$. The growing path uses $\lceil\log d/\log\log D\rceil$ centers. The independent-thinning calculation explains the $3/8$ density exponent for triple lists. A square-root surplus for triples and the exact graph list edge coloring conjecture remain open here.

## III. Arbitrary correspondence covers and total coloring

For fixed rank $r\ge2$ and fixed pair bound $\mu$, the correspondence chromatic index satisfies

$$
\chi'_{\mathrm{DP}}\le D+\lceil C^4D^{1-1/r}(\log D)^{3/r}\rceil,
\qquad C=C(r,\mu).
$$

The inconsistent triangle on a claw prevents a general encoding by one injective slot name per incidence. The proof uses endpoint equalization, inclusion–exclusion for groups of conflicting tokens and a cubic moment bound.

Coloring vertices first gives $\chi''_\ell\le\chi'_\ell+2$ and $\chi''_{\mathrm{DP}}\le\chi'_{\mathrm{DP}}+2$ for loopless multigraphs. Thus the graph total bounds are $B_2(\Delta)+2$ and $\Delta+\lceil C^4\sqrt{\Delta}(\log\Delta)^{3/2}\rceil+2$ at fixed multiplicity. Weak total coloring costs at most $r$ extra tokens in either model. For $r$-uniform systems with $r\ge3$ and fixed pair bound, both strong total indices are at most $(r-1)D+1$. Recursive transversal examples force $(r-1-o(1))D$, and affine lines over $\mathbb F_3$ attain $2D+1$ for triples of large degree.

## Comparison

The entries give additive surpluses or uncovered fractions. The manuscript states the hypotheses and gives full references.

| Problem | Previous comparison | Present estimate |
| --- | --- | --- |
| Graph lists | Molloy–Reed, $O_\mu(\sqrt D\log^4D)$. Molloy announced power $2/5$ for graphs at [UCSD](https://www.math.ucsd.edu/seminar/improved-bound-list-colouring-conjecture) and [RSA](https://www.dmg.tuwien.ac.at/rsa2025/) | Power $3/8$ with $(\log D)^{1024}$ at bounded multiplicity |
| Regular triples | Alon–Kim–Spencer, $O(D^{-1/2}\log^{3/2}D)$ for linear systems | At most $\tfrac12 D^{-5/8}(\log D)^{896}$ at bounded pair degree |
| Regular $k\ge4$ | [Kang–Kühn–Methuku–Osthus](https://arxiv.org/abs/2010.04183) improve $1/(k-1)$ subject to a growth condition on $D$ and $N$ | Gain $1/((k-1)k(k-2))$ in the exponent of $d$ before logs, uniform in $N$ |
| Triple lists at fixed pair degree | Molloy–Reed power $2/3$. The rank-three list parameter in [Gould–Kelly](https://arxiv.org/abs/2511.11375) is capped at $D^{1/3}$ | Power $5/8$ with $(\log D)^{260}$ |
| DP edges | [Peng–Wu](https://doi.org/10.5281/zenodo.25016112) give power $1-1/r$ with logarithmic exponent $5/2$ for linear systems | Logarithmic exponent $3/r$ at the same power, allowing fixed pair degree |

## Repository files

| File | Contents |
| --- | --- |
| `main.tex` | Complete analytic proofs, scope of the finite checks and bibliography |
| `verify_sub_two_fifths.py` | Two frozen triples, powers, conditional centering, padding and switches |
| `verify_allk_allr_aks.py` | Path counts, incidence operators, selection, degree deficits and lists |
| `verify_dp_and_total.py` | Correspondence groups, total coloring and additional operator tests |
| `README.md` | Statements, comparisons and reproduction commands |
| `CITATION.cff` | Citation metadata |
| `.zenodo.json` | Preprint deposit metadata |

## Reproducing the finite checks

Run from the repository root with Python 3 and the standard library. Each script uses exact integer and rational arithmetic.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_sub_two_fifths.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_sub_two_fifths.py
OMP_NUM_THREADS=1 python3 -W error -I -B verify_allk_allr_aks.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_allk_allr_aks.py
OMP_NUM_THREADS=1 python3 -W error -I -B verify_dp_and_total.py
OMP_NUM_THREADS=1 python3 -O -W error -I -B verify_dp_and_total.py
```

Successful runs report `PASS`. The first two programs report AST counts `0/0/0/0` for assertions, floating or complex literals, true division and forbidden calls. The third reports `[0, 0, 0, 0]` for forbidden calls, pass statements, assertions and exception handlers, and checks inexact literals separately.

- **Part I** covers 161 leaf patterns, 24 fixed-parameter and 48 variable-parameter affine endpoint rows, 729 three-layer histories, 2,048 rank-11 survival states, 896 one-mark changes, 930 exact corrected rows modulo translations, 7,098 padding triples, simultaneous switches, 243 list assignments with parallel edges and 29 semantic negative controls.
- **Part II** covers ranks 3, 4, 5, 6, 7, 8 and 10, with 47,182 pin endpoint comparisons, 249,026 mixed center and leaf levels, 56 cyclic Gram and filter cases, 149,717 path pin patterns, 28 affine deficiency cases, 260 selection outcomes with 768 nontrivial corrected rows, 470 finite list instances and 31 semantic negative controls.
- **Part III and operator tests** cover 35,810 density and pin endpoints, 24 Dirichlet polynomial filter certificates, 260 triple and 60 four-uniform stars, 129 selection states, 15 DP group states, 31,250 endpoint-deletion total-coloring patterns, strong clique tests at $(r,d)=(3,4),(4,3),(5,2)$ and 27 semantic negative controls.

The finite checks exercise selected inequalities, operators and examples. All probabilistic, spectral, adaptive-induction and local lemma arguments for arbitrary finite inputs are proved analytically in `main.tex`.
