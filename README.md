# A sub-square-root error for list edge coloring

**Peiwei Wu and Qian Peng**  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · December 12, 2026

[Preprint PDF](main.pdf) · [Manuscript source](main.tex) · [Companion verifier](verify_list_edge_subhalf.py) · [Repository](https://github.com/zxcipo753/list-edge-coloring-below-square-root)

## Theorem

Let $\alpha=49999/100000$. For any fixed integer $\mu\ge 1$, set

$$
B=\bigl(10^6(\mu+1)\bigr)^{2^{2^{40}}},\qquad
X_0=B^{2^{200}},\qquad D_0(\mu)=X_0^{100000}.
$$

Suppose each job has a list of at least $D+\lceil16D^\alpha\rceil$ pairwise disjoint pairs of slots. Each slot occurs at most $D$ times across all lists, and each pair occurs at most $\mu$ times. For every integer $D\ge D_0(\mu)$ one can choose one pair per job so that all chosen pairs are disjoint.

### List edge coloring

For a finite loopless multigraph of maximum degree $\Delta\ge D_0(\mu)$ and multiplicity at most $\mu$,

$$
\chi'_\ell(G)\le \Delta+\lceil16\Delta^\alpha\rceil.
$$

Each edge $uv$ is a job, and each listed color $c$ offers the pair of slots $(u,c)$ and $(v,c)$. Simple graphs have $\mu=1$. Greedy coloring below the threshold gives the uniform bound $\Delta+(17+D_0(\mu))\Delta^\alpha$ for every $\Delta\ge1$. The exact list edge coloring conjecture remains open.

### Full rainbow matchings

In a properly edge-colored loopless multigraph of maximum degree at most $D$ and multiplicity at most $\mu$, color classes of size at least $D+\lceil16D^\alpha\rceil$ suffice for a matching containing one edge of every color when $D\ge D_0(\mu)$. The classes are the job lists. The number of colors is unrestricted.

### Nearly perfect matchings in $3$-uniform hypergraphs

As an immediate consequence of the local matching proposition, every nonempty $D$-regular $3$-uniform hypergraph $\mathcal H$ on $N$ vertices with pair degrees at most $\mu$ and $D\ge D_0(\mu)$ admits a matching whose uncovered vertex set $U$ satisfies $\sum_{x\in U,\,x\ne v}\deg_{\mathcal H}(v,x)<D^{49992/100000}$ for every vertex $v$, and in particular

$$
|U|<\frac{N}{2}\,D^{-50008/100000}.
$$

This improves the classical $O(ND^{-1/2}\log^{3/2}D)$ bound of Alon, Kim, and Spencer in the $3$-uniform case uniformly in $N$ and for any fixed pair-degree bound $\mu$.

## Proof

1. **Reserve and regularize.** Sample slots before choosing any assignments. Complete the remaining assignment triples to a regular system by adding padding across copies.
2. **Choose centers early.** Protect the first matching layer and keep a separate matching of centers. Replacing a center by three arms uses six free leaves. The degree through a surviving leaf has scale $D^3p^5$ under independent thinning, compared with $Dp^2$ for direct assignments.
3. **Correct the weights.** Exact joint survival probabilities center the degree errors. Removing whole edges controls their projections in the incidence quadratic form. A Chebyshev polynomial with a normalized Dirichlet kernel as residual corrects degrees using only nearby trials.
4. **Track the losses.** Bounds through up to six specified leaves control pair degrees and center loads. Local weight functions count both vertices missed at the stopping time and losses to singleton selections.
5. **Finish by switches.** Each remaining job requests one reserved slot. Moving a protected assignment to its own reserved pair frees the other slot. A local lemma chooses the switches simultaneously.

The introduction compares the proof with Molloy and Reed's published bound and Michael Molloy's stronger announced exponent of $2/5$ for simple graphs ([UCSD, 2024](https://www.math.ucsd.edu/seminar/improved-bound-list-colouring-conjecture) and [RSA, 2025](https://www.dmg.tuwien.ac.at/rsa2025/)).

## Files and verification

| File | Contents |
| --- | --- |
| `main.tex` | Self-contained proof, bibliography and scope of the finite checks |
| `verify_list_edge_subhalf.py` | Exact scalar bounds, finite matching experiments and 22 negative controls |
| `README.md` | Theorem, proof outline and usage |
| `CITATION.cff` | Citation and author metadata |
| `.zenodo.json` | Preprint deposit metadata |

Run with Python 3.9 or newer and the standard library.

```sh
python3 verify_list_edge_subhalf.py --mode fast
python3 verify_list_edge_subhalf.py --mode full
```

Both modes use integer and rational arithmetic. They check the cubic recursion by dyadic enclosures, the uniform exponent inequalities, and finite instances of the sampling, matrix correction, padding and switch operations. Full mode extends the ranges of the polynomial, padding, star and coloring tests. Omitting `--mode` selects full mode.

The expected output in either mode is

```json
{"alpha":"49999/100000","ast":[0,0,0,0],"center_layers":10225,"negative_controls":22,"scope":"arithmetic and finite operators","status":"PASS"}
```

The four syntax counts cover floating or complex literals, true division, disallowed direct calls and imports outside the allowlist. The concentration inequalities, dependent-product estimates and existence arguments for arbitrary input sizes are proved analytically in the manuscript.
