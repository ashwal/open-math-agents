# Excluding a 24-point blocking four-arc in PG(2,13)

**Every 24-point blocking set in the plane over the field of 13 elements has a line containing at least five of its points.** A stronger statement has a sharp answer. If a selected point lies on at least five tangents and every line through it has at most four selected points, the largest intersection anywhere in the plane has size eight or nine. Both occur.

## A selected point on five or six tangents

If all lines had loads one through four, counting lines, incidences and ordered pairs of selected points would give $\sum t_i=183$, $\sum i t_i=336$, and $\sum i(i-1)t_i=552$. Thus $t_2+t_3=30$, $3t_4=123-t_3$, and $t_1\ge112>4\cdot24$. Some selected point $P$ lies on at least five tangents. The other 23 points require at least eight of the fourteen lines through $P$, because each can contain only three further points. Hence $P$ has five or six tangents.

As in the [23-point proof](../size23/README.md), place $P$ at vertical infinity and three tangent directions at $\infty,0,1$. Six tangents give eight occupied finite columns, seven of size three and one of size two. Five tangents give nine occupied columns. Their total deficit from nine triples is four, supplied by four doubles, one singleton and two doubles, or two singletons.

## The ten possible pencils

Let $A_x$ be the ordinates in column $x$. The degree-23 polynomial

$$
R(T,M)=\prod_x\prod_{y\in A_x}(T+xM-y)
$$

vanishes on all 169 field pairs because every nonvertical line meets a selected point. Reduction by $T^{13}=T$ and $M^{13}=M$ lowers total degree by 12. The resulting polynomial has individual degrees at most 12 and vanishes identically by two applications of the univariate root bound. Hence at homogeneous degrees $d=23,22,21,20$ the original coefficients of $T^iM^{d-i}$ vanish for $d-12\le i\le12$. The first of these tests depends only on the column sizes.

| Tangents at the selected point | Normalized multiplicity assignments | Passing the top-degree equations | Projective pencil classes | Final point arrays |
| --- | ---: | ---: | ---: | ---: |
| Six | 1,320 | 80 | 2 | 4,254 |
| Five | 22,770 | 330 | 8 | 10,629 |

The projectivities used here only choose coordinates. The tests cover sets with arbitrary projective stabilizer. The stabilizer of $P$ induces the full projective group on its pencil, as shown by the explicit matrix lift in the [23-point proof](../size23/README.md).

## Recover the affine point sets

Specify each column by the first three nonleading coefficients of its monic ordinate polynomial. A column of size one or two has zero in the unused positions. All possible triples of coefficients can be enumerated directly from subsets of the field. At each of the three homogeneous degrees after the leading one, the equations are linear in the new coefficients when the earlier ones are fixed. Translation and shear set the sums in the first two occupied columns to zero. Common scaling sets the first remaining nonzero sum to one, with the all-zero case also retained.

The first verifier reduces the linear systems over the field. After the first level, write $u$ and $v$ for the free coefficients of levels two and three. A mixed term in the third level contains either three first coefficients or one first and one second coefficient. The third-level right-hand side is therefore affine linear in $u$. Evaluating at zero and at the unit vectors determines it exactly. The enumerator tries every admissible value of $u$ and $v$, checks the pivot coefficients against the allowed column subsets, and emits each surviving array. Python reconstructs the coordinates and checks every nonvertical line. Each blocking example is checked again on all 183 homogeneous projective lines.

Of 14,883 complete arrays, 38 block every line with maximum load eight, and eight do so with maximum load nine. The other arrays miss at least one line. The two maxima and the exclusion of cap four follow. [Per-class results and array digests](expected.log)

The 46 blocking arrays represent 17 projective equivalence classes under this pencil hypothesis. In 14 classes, deleting the unique removable point gives the [23-point set on three nonsquare rays](../size23/README.md). The other three classes are inclusion-minimal. Their pairs of maximum load and stabilizer order are $(8,1)$, $(8,2)$, and $(9,1)$. The verifier tests all frame maps compatible with the incident line loads and prints homogeneous coordinates for each minimal class. [Classification checker](classify24.py)

```sh
sh verify.sh
python3 independent.py
```

Use Python 3.10 or later and a C++17 compiler. The second program independently regenerates the projective group using translation, dilation, and inversion. It solves each coefficient system by matching sums over two disjoint halves of the column set and tests every resulting array directly. [Independent enumerator](../pencil_replay.cpp)

Illés and Pisinger gave a 24-point blocker with maximum five. Combining their example with the exclusion proves that **the minimum possible maximum load at size 24 is five**, with no symmetry or pencil assumption. [Illés and Pisinger](https://doi.org/10.1023/A:1026517829321) · [Checked 24-point coordinates](../CapFive.lean)
