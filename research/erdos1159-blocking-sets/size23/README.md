# Excluding a 23-point blocking four-arc in PG(2,13)

**Every 23-point blocking set in the plane over the field of 13 elements has a line containing at least five of its points.** In fact, suppose a point of a 23-point blocking set lies on at least six tangents and every line through that point contains at most four selected points. Then the maximum over **all** lines is exactly eight. The computation produces explicit examples attaining eight.

## Six tangents at one point

Suppose the 23 points meet every line in one to four points. Write $t_i$ for the number of lines meeting them in $i$ points. Counting lines, incidences, and ordered pairs of distinct points gives

$$
\sum_i t_i=183,\qquad \sum_i i\,t_i=322,\qquad
\sum_i i(i-1)t_i=506.
$$

It follows that $t_2+t_3=25$, $3t_4=114-t_3$, and $t_1\ge120$. Since $120>5\cdot23$, some selected point $P$ lies on at least six tangents. In the pencil of 14 lines through $P$, the other 22 points require at least eight lines because each line contains at most three points besides $P$. Thus exactly six lines are tangents. The eight other lines have either six triples and two pairs of additional points, or seven triples and a singleton. From here on, the four-point upper bound is used only in the pencil through $P$.

Move $P$ to $(0:1:0)$ and take a tangent as the line at infinity. For a matrix with $ad-bc\ne0$, the projectivity

$$
(X:Y:Z)\longmapsto(aX+bZ:Y:cX+dZ)
$$

fixes $P$ and acts on its pencil by the corresponding fractional linear transformation on $(X:Z)$. We can therefore send three tangents to $\infty,0,1$. The resulting line at infinity still meets the set only in $P$. The remaining 22 points lie in eight vertical columns. The multiplicities $k_x$ satisfy $k_0=k_1=0$. Selecting three more empty finite columns and the exceptional occupancies gives $\binom{11}{3}\bigl(\binom82+8\bigr)=5{,}940$ choices.

## Necessary polynomial equations

Write $A_x$ for the ordinates in column $x$ and form

$$
R(T,M)=\prod_x\prod_{y\in A_x}(T+xM-y).
$$

Every nonvertical line $y=Mx+T$ must meet the 22 affine points, so $R$ vanishes on all 169 pairs $(T,M)$. Reduce monomials using $T^{13}=T$ and $M^{13}=M$. The remainder has degree at most 12 in each variable and vanishes on the entire grid. Applying the univariate root bound in each variable shows that every coefficient of the remainder is zero. Each reduction lowers the total degree by 12, and $\deg R=22$. Hence each coefficient of total degree greater than 10 whose individual exponents are at most 12 was zero already.

We use degrees $d=22,21,20,19$. In each degree the coefficients of $T^iM^{d-i}$ must vanish for $d-12\le i\le12$. The top degree depends only on the column multiplicities. Exactly 90 choices survive. The 2,184 projectivities of the pencil partition these normalized choices into three classes of sizes 20, 10, and 60. A second verifier searches all 90 choices directly.

For each column let $e_{x,j}$ denote the coefficient of $U^{k_x-j}$ in the monic polynomial with roots $A_x$. Substituting $U=T+xM$ gives the column's factor of $R$. Once the coefficients of orders less than $j$ are known, the only unknown terms at degree $22-j$ are

$$
\sum_{x:\,k_x\ge j}e_{x,j}(T+xM)^{k_x-j}
\prod_{u\ne x}(T+uM)^{k_u}.
$$

The required coefficients therefore form a linear system in the $e_{x,j}$. We solve it successively for $j=1,2,3$. Possible prefixes for each column come from enumerating all subsets of $k_x$ distinct elements of the field. A full monic polynomial recovers its set of roots uniquely.

The affine changes $y\mapsto ay+bx+c$, $a\ne0$, preserve column sizes and all line incidences. We can set the first coefficient to zero in the first two occupied columns, since their abscissae are distinct and their sizes are invertible in the field. Scaling then sets the first remaining nonzero coefficient of order one to 1. The enumeration keeps the case in which all those coefficients vanish.

## Reproduction and positive controls

Run the following commands here with Python 3.10 or later. The second command also requires a C++17 compiler. The Python verifier uses Gaussian elimination over the prime field. The C++ verifier enumerates choices in each half of the set of columns and matches their coefficient sums. Both count line incidences directly at the end.

```sh
python3 verify.py
python3 all_charts.py
```

| Column class | First layer | Second layer | Complete arrays | Blocking arrays |
| --- | ---: | ---: | ---: | ---: |
| 20 choices | 15 | 4,394 | 181 | 7 at maximum load 8 |
| 10 choices | 15 | 91,260 | 258 | 0 |
| 60 choices | 15 | 2,535 | 27 | 0 |

All 466 complete arrays over the three representatives were checked directly. The Python verifier also re-expands the original bivariate product at each leaf and checks the positive controls on all 183 homogeneous lines. The independent C++ run starting from all 90 choices tested 7,820 complete arrays, of which 140 block every line. Every one of those 140 has maximum load eight. These counts include different coordinates for the same geometric configuration. [Python output and an explicit example](expected.log) · [Independent exhaustive verifier](all_charts.py)

## The unique configuration under the pencil hypothesis

The seven blocking arrays form one projective equivalence class. A representative consists of the origin, the points $(u,0),(u,u),(u,-u)$ for the six nonsquares $u$ in the field, and the four points at infinity of slopes $0,6,7,\infty$. Its 183 lines have loads $1,2,3,4,7,8$ with respective counts $104,51,6,19,2,1$. Each of the 23 selected points has a private tangent, so deleting any one of them destroys the blocking property.

The verifier fixes four selected source points with no three collinear. It enumerates every ordered target frame whose four points have the same incident line loads, computes the corresponding projectivity, and checks the image of the entire set. A projectivity is determined by the image of a frame. The enumeration gives 12 maps from each of the seven arrays to the first, including its full stabilizer of order 12. It also checks the representative above in its own affine coordinates. This classifies the 23-point blockers satisfying the six-tangent pencil hypothesis. [Frame and line-incidence checks](classify.py)

The Rédei polynomial method is classical. Blokhuis, Brouwer and Wilbrink classified minimum-size non-Rédei blocking sets at 21 points in this plane. Size-23 blocking sets were already known, including Rédei-type constructions with a ten-point line. This argument concerns the four-point upper bound at size 23. We found no earlier proof of this exclusion. [Blokhuis, Brouwer and Wilbrink](https://doi.org/10.1515/advg.2003.2003.s1.245) · [Danielsson](https://doi.org/10.1007/s00022-007-1888-9) · [Harrach and Mengyán, Theorems 1.2, 1.3 and 4.5](https://msp.org/iig/2008/6-1/iig-v6-n1-p14-p.pdf)
