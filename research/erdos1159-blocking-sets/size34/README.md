# Two-secant counts at size 34

**Every 34-point blocking set in $\mathrm{PG}(2,13)$ has a line containing at least five of its points.** A cap-five example attains this bound. In an arbitrary plane of order 13, integral incidence certificates require any putative cap-four blocker to have three, six or nine two-secants. A two-secant contains exactly two selected points. All three possibilities are excluded in the field plane. [Cap-five example](../IPExtension.lean) · [Six-line exclusion](six/README.md) · [Nine-line exclusion](nine/README.md)

## Recovering the set from its two- and three-secants

Let $B,C$ be disjoint sets of lines and let $a(p),b(p)$ count their incidences at $p$. A 34-point set $S$ meets every line in one to four points precisely when some such $B,C$ satisfy

$$
|B|+|C|=25,\qquad 3\mid |B|,\qquad
b(p)-a(p)\equiv
\begin{cases}0 & p\in S,\\1 & p\notin S\end{cases}\pmod3.
$$

For the forward implication take the two- and three-secants. Counting lines, incidences, and pairs gives the two cardinality conditions. Counting the selected points on the pencil through $p$ gives the residue. Conversely the indicator of $S$ is congruent to $1+a-b$. Summing on a line $\ell$ gives its load $x\equiv1+1_B(\ell)-1_C(\ell)\pmod3$. On the lines in $B$ and $C$, the expression $(x-1)(4-x)$ is at most two. Elsewhere it is at most zero. The incidence moments give 50 for its sum over all lines, and the proposed upper bounds also sum to 50. Each line therefore attains its bound. Its load is two in $B$, three in $C$, and one or four elsewhere. Both directions are formalized in Lean. [Reconstruction theorem](../BlockingFourBoundary34.lean)

## An integer certificate for each discarded count

Write $B_0=|B|$, $C_0=25-B_0$ and $s=1_{p\in S}$. At each point a possible pencil gives counts $(t,a,b,d)$ of incident lines of loads one through four. They obey $t+a+b+d=14$ and $a+2b+3d=20+13s$. Each pencil contributes a row with nine entries. The first six count points, two-secant incidences and three-secant incidences separately outside and inside $S$. The last three entries are $\binom a2,ab,\binom b2$. Their global totals are

$$
(149,12B_0,11C_0,34,2B_0,3C_0,\tbinom{B_0}{2},B_0C_0,\tbinom{C_0}{2}).
$$

For $B_0=21$ the verifier first removes any point type that cannot be completed by thirteen other point types on an incident line. The totals used in this removal come from the fact that every other line meets the chosen line once. For each of $B_0=0,12,15,18,21,24$ the verifier then checks a nine-entry integral vector. Its dot product with each remaining point row is nonnegative, while its dot product with the required total is respectively $-27,-9,-9,-18,-9,-36$. Hence none of these counts can occur. The remaining multiples of three are three, six, and nine. The verifier uses only integer arithmetic. [Verifier](spectrum.py) · [Multipliers](spectrum34_multipliers.json)

## Excluding three two-secants in the field plane

Suppose there are three two-secants and 22 three-secants. On a two-secant the pencil congruence gives $b+2a+1_S\ge4$ at each point. Summing on that line gives $22+32+2=56$, so equality holds at all 14 points. Consequently the three two-secants form a triangle. Its vertices are outside $S$ and have $(a,b)=(2,0)$. The other points on the sides have $(a,b)=(1,1)$ when marked and $(1,2)$ otherwise. Off the triangle write $b=3t$ at marked points and $b=1+3t$ elsewhere. Summing incidences and pairs of three-secants gives $\sum\binom t2=1$. Exactly one off-side point is on six or seven three-secants, and every other off-side point is on zero, one, three, or four. [Lean proof of the exceptional point](../BlockingFourBoundary34.lean)

Take the three sides as coordinate axes. A diagonal coordinate change sends the exceptional point to $(1:1:1)$. The three-secants avoid the vertices, so each has coefficients $(u,v,1)$ with $u,v\ne0$. The exceptional lines have $u+v+1=0$, leaving eleven possibilities. We enumerate each choice of six or seven, and then search for a completion to 22 lines. A nonvertex side point needs one or two incidences. An ordinary off-side point permits zero, one, three, or four. When a partial selection violates a lower condition the search branches over every available line that can repair it. As soon as a point reaches its upper limit, the search excludes any further line through it. Every admissible completion has a branch. The search even allows every possible number of remaining off-side points with zero incidences.

The coordinate permutations fixing $(1:1:1)$ reduce the 462 six-line choices and 330 seven-line choices to 83 and 62 classes. A separate run without this symmetry reduction checked all 792 choices. The code constructs the 183 homogeneous points and the incidences of each of the 144 candidate lines directly. The reduced run visited 72,012,786 nodes. The full run visited 389,213,263 nodes. Neither found a completion. [Coordinate verifier](referee.cpp) · [Per-run counts and digests](verify.py)

For six or nine two-secants there is a further necessary condition in every order-13 plane. At a point on a two-secant the nonnegative integral weight $(b+2a+1_S-4)/3$ sums on each two-secant to $(|B|-3)/3$. Thus the total weight on each such line is one or two, respectively. [Lean proof](../SideWeight34.lean)

The six-line case has also been exhausted using this condition. Its 63 projective line arrangements give 1,107 placements after accounting for their symmetries. Each placement was excluded by native enumeration and independently by a checked LRAT proof. [Six-line proof and verification](six/README.md)

For nine two-secants the putative spectrum is $(74,9,16,84)$. Choosing the nine lines first leaves a search for sixteen three-secants. The 405,923 projective classes with at most three concurrent lines, plus the cases with higher concurrence, give no completion. [Complete nine-line proof](nine/README.md)

## Reproduction

```sh
python3 spectrum.py
python3 verify.py
python3 verify.py --raw
```

Use Python 3.10 or later and a C++17 compiler. The last two commands build their own temporary executable and verify the transcript digest. The main [Lean audit](../verify_lean.py) checks the abstract-plane theorems against the pinned Mathlib toolchain.
