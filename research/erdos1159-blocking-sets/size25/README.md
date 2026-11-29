# Excluding 25 points in the field plane of order 13

**Every blocking set of 25 points in $\mathrm{PG}(2,13)$ has a line containing at least five of its points.** A checked 25-point example attains five. The exclusion uses all projective sets of this size, including those with trivial stabilizer. [Cap-five example](../NestedCapFive.lean)

## Finding two tangent pencils

Suppose all 183 lines meet a 25-point set in one through four points. Let $t_i$ count the lines of load $i$. Count the lines, the 350 incident point-line pairs and the 600 ordered pairs of distinct points. These counts give

$$
t_2+t_3=34,\qquad 3t_4=133-t_3,\qquad t_1=149-t_4\ge105.
$$

Each marked point lies on at most six tangents. Its other 24 marked points require at least eight of its 14 lines. If $h$ marked points lie on at least five tangents, then $105\le t_1\le4(25-h)+6h$, giving $h\ge3$. Choose two of them as anchors. Their joining line contains $r=2,3$ or $4$ marked points.

Send that joining line to infinity and the anchors to the horizontal and vertical directions. The $25-r$ affine points have column counts $A_x$ between zero and three. Five or six of the 13 columns are empty. Row counts satisfy the same conditions.

## A finite-field coefficient test

Let $D$ be the $r-1$ marked finite slopes, including the horizontal one. For every intercept $T$ and slope $M$, either $M\in D$ or the line meets an affine marked point. Thus

$$
F(T,M)=\prod_{m\in D}(M-m)\prod_{(x,y)\in S_{\mathrm{aff}}}(T+xM-y)
$$

vanishes on the field grid. Its total degree is 24. Reducing by $T^{13}=T$ and $M^{13}=M$ forces the coefficient of $T^{12}M^{12}$ to be zero. Only the highest homogeneous part can contribute. This says $[T^{12}]\prod_x(T+x)^{A_x}=0$. Transposing the axes applies the same test to the rows. The general finite-field statement is formalized in Lean. [Grid certificate](../GridCertificate.lean)

Make two empty columns have coordinates zero and one. Enumerate multiplicities and quotient by $x\mapsto ax+b$ with $a\ne0$. Independent affine changes in $x$ and $y$ preserve both anchors. Swapping the axes permits unordered pairs. The second generator normalizes one pencil with a tangent at infinity and uses all 2,184 projectivities of the parameter line to move a secant to infinity. Both generators return the same representatives. A third implementation uses inversion in a tangent direction. [Direct generator](anchors.py) · [Projective generator](via_pgl.py) · [Inversion check](check_margins.cpp)

| Marks at infinity | Raw distributions | Pass polynomial test | Affine classes | Unordered pairs | Primary search nodes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1,320 | 180 | 9 | 45 | 808,735 |
| 3 | 5,940 | 390 | 20 | 210 | 14,248,040 |
| 4 | 18,810 | 1,820 | 91 | 4,186 | 440,187,594 |

## Exhausting each pair

Introduce a Boolean variable for each affine cell with positive row and column counts. Require the prescribed row and column sums. One additional variable $d_m$ for each nonzero slope chooses the remaining $r-2$ infinity points. For each of the 156 lines of these slopes, impose

$$
1\le d_m+\sum_{y=mx+b}\mathbf 1_{(x,y)\in S}\le4.
$$

Together with the two anchor pencils and the joining line, this accounts for all 183 lines. Every solution gives a blocker in the chart.

The primary search propagates tight cardinality bounds and keeps a reversible trail. When a lower bound still needs a point, it branches on the first available variable included, excluding earlier ones from subsequent branches. The independent C++ search scans whole constraints on every pass. The primary search excluded all 4,441 cases in 455,244,369 nodes. The independent search excluded each of the same pairs in 1,110,058,537 nodes. Positive controls use three real homogeneous configurations, one for each choice of $r$. The verifier checks any returned positive against all 183 lines. A separate comparison against brute force covers 16,000 small Boolean systems. [Primary search](search.cpp) · [Second search](independent.cpp) · [Positive controls](controls.py) · [Boolean controls](test_bounds.cpp)

## Reproduction

Use Python 3.10 or later and a C++17 compiler supporting unsigned 128-bit integers, such as GCC or Clang. The programs build in temporary directories. The primary verifier checks the node count and input/output digest in each row. The second program generates and solves its own instances.

```sh
sh verify.sh
python3 independent.py --jobs 2
```

The first command accepts `--secant 2`, `--secant 3` or `--secant 4` to replay one part. The polynomial technique has classical precedents in work on small blocking sets. [Blokhuis, Brouwer and Wilbrink](https://doi.org/10.1515/advg.2003.2003.s1.245)
