# Excluding nine two-secants at size 34

**No 34-point blocker in $\mathrm{PG}(2,13)$ with cap four has nine two-secants.** The signed incidence and point-pencil counts leave only three, six or nine two-secants in an arbitrary plane of order 13. The three field-plane exclusions together rule out size 34. A cap-five example at this size is already known. [Other spectra](../README.md) · [Cap-five example](../../IPExtension.lean)

## The constraints

Suppose $B$ consists of the nine two-secants and $C$ of the sixteen three-secants. Let $a,b$ be their incidence counts at a point and $s$ its membership indicator. The point pencil gives $b-a\equiv1-s\pmod3$. Once $a,b$ are fixed there is at most one $s\in\{0,1\}$, and exactly $(20+13s-a-2b)/3$ lines in its pencil must be four-secants. The number of one-secants is the rest of its 14 lines. Both counts must be nonnegative integers.

On the union of the nine lines the weight $w=(b+2a+s-4)/3$ is a nonnegative integer. Each line in $B$ contains two marked points and has total weight two. Put $v=(b+2a+s-1)/3$ at every point. Further incidence counts give $\sum_p\binom{v(p)}2=12$. In fact the sum is 1, 6 or 12 for three, six or nine two-secants, respectively. Lean proves this identity for every order-13 plane. If $n_i$ counts points on $i$ two-secants, the same abstract hypotheses give $2n_3+5n_4+8n_5\le9$. The enumerator below uses the looser bound of six triple concurrences. [Side weights](../../SideWeight34.lean) · [Quadratic identity](../../MomentCharge34.lean) · [Abstract constraint on multiple intersections](../../BudgetNine34.lean)

## Four or five concurrent two-secants

At a point on four or five two-secants the weight is two. Every other point on its two-secants consequently has weight zero. Six or more concurrent lines would already require more than two. In dual coordinates send the line containing the four or five dual points to infinity. Write $H$ for these ideal directions and $T$ for the remaining five or four affine dual points. No pair of points of $T$ determines a direction in $H$, because that would produce another positive-weight concurrence on a saturated line.

The verifier normalizes every ordered affine triangle in $T$, or an ordered pair and an exterior basis point when $T$ is collinear. It then takes every possible $H$ up to the stabilizer of the normalized $T$. A collinear residual five-set is covered in the fivefold case. This gives 6,427 fourfold and 998 fivefold arrangements. For directions in $H$, lines through $T$ prohibit any dual point of $C$. The other lines of such a direction require one or two. A dual line missing $B$ permits zero or one modulo three. A separate Python search imposes these necessary conditions and $|C|=16$. It excludes all arrangements in 18,978 and 1,078 nodes, respectively. [Affine normalization](high_concurrence.py) · [Independent grid search](grid_referee.py)

## At most three concurrent two-secants

Here the nine dual points have at most three collinear. Normalize a projective frame and extend one point at a time. An invariant of each point, built from the collinear triples through it and their neighbors, allows a canonical deletion. Every set has a point of maximal invariant that can be chosen as the last addition. Among the ordered frame normalizations choose a canonical key and retain one representative per key. The counts for sizes five through nine are 7, 88, 1,429, 25,851 and **405,923**. The last agrees with the earlier published classification, including incomplete arcs. [Generator](census.cpp) · [Coolsaet and Sticker, §3.2, Table 7](https://backoffice.biblio.ugent.be/download/2118958/3100009)

An independent canonicalizer uses a different point invariant and frame order, checks that the representatives are pairwise inequivalent, computes their stabilizers, and counts all permitted one-point extensions. If $O$ is an orbit and $e(O)$ is its number of permitted extensions from one representative, double-counting inclusions requires $\sum_{O\text{ at }k-1}|O|e(O)=k\sum_{O\text{ at }k}|O|$. At size four the initial cases are frames and sets with exactly three collinear. Checking the identity at every size proves coverage independently of the published numerical total. The nine-point orbits account for **327,341,236,145,924 labeled subsets**. [Independent orbit and extension counts](orbit_mass.cpp)

A triple concurrence uses at least one of the two weight units on each of its three lines. This discards 12,424 classes with more than six such points, and 194,121 more with over two on a single line. A separate incidence pass checks every discard from its coordinates. The remaining 199,378 classes have these counts.

| Triple concurrences | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Classes searched | 110 | 2,155 | 18,125 | 64,319 | 85,835 | 28,319 | 515 |

For each class, the native search chooses 16 three-secants among the remaining lines. Each point retains all possible $b$ values compatible with its current and available lines. A short dynamic program along each line of $B$ enforces totals of two marked points and two units of weight. Global bounds enforce 34 marked points and the quadratic identity above. In a pencil requiring another line, branching by the first selected available line covers every completion. The same branching over all available lines handles a remaining global obligation. All 199,378 searches returned negative in **13,658,509 nodes**. The verifier rejects a timeout, a positive result or a missing class. [Search](search.hpp) · [Complete replay](verify.py)

The ordered class list has SHA-256 `938660bf324f83b5a9ccff666ab1be24658627303a2ede60fa14277e208aacf2` and the complete ordered transcript has SHA-256 `c526a8808dd62018676494f0f76c76d9229152feae997a4ff766876dcf793ed9`. A separate Boolean model also enforces all 183 original line loads. Independently checked LRAT proofs are available by regeneration for 42 sampled arrangements spanning every family, including the most expensive native sample in each of the one-to-five-triple groups. The exhaustive result uses the native search. [Primal line encoding and proof checks](verify_samples.py) · [Fixed sample](samples.json)

## Reproduction

Use Python 3.10 or later and a C++17 compiler. The main verifier builds and runs in a temporary directory. The second command also requires CaDiCaL with ASCII LRAT output and the public checker. [Checker source revision](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

```sh
python3 verify.py --jobs 2
python3 verify_samples.py cadical lrat-check --jobs 2
```

The main command accepts `--part high` and `--part census` for the two parts of the exclusion.
