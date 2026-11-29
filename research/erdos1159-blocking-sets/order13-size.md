# How many points could a blocking four-arc have in order 13?

Suppose $S$ meets every line of a projective plane of order 13 in one to four points. Then $23\le |S|\le34$. The argument uses incidences in an arbitrary projective plane. [Lean theorem](BlockingFourOrder13.lean#L590)

Write $k=|S|$, and let $t_i$ count the lines containing $i$ selected points. Put $B=t_2$ and $C=t_3$. The plane has 183 lines and 14 lines through each point. Counting all incidences and all ordered pairs of distinct selected points gives $\sum_i it_i=14k$ and $\sum_i i(i-1)t_i=k(k-1)$. Hence

$$
(2k-57)^2+8(B+C)=321.
$$

The general gap theorem gives $B+C=0$ or $B+C\ge13$. The first alternative would make 321 a square. Thus $(2k-57)^2\le217$, leaving $22\le k\le35$. [General gap theorem](BlockingFourOrder13.lean#L189)

For each point let $a,b,d$ count its incident 2-, 3-, and 4-secants. The pencil of lines through the point counts all selected points, giving $a+2b+3d=k-14$ at an exterior point and $a+2b+3d=k-1$ at a selected point. Also $\sum\binom a2=\binom B2$ over all points, since two distinct 2-secants meet once.

## Excluding 35 points

At $k=35$ one has $B+C=19$. Every selected point satisfies $a-b\equiv1\pmod3$, so $2a+b\ge2$. Summing gives $4B+3C\ge70$ and therefore $B\ge13$. At every exterior point $a-b\equiv0\pmod3$. This implies $a\le b+\binom a2$ by checking $a=0,1,2$ and using $\binom a2\ge a$ for $a\ge3$. There are 12 exterior points on a 2-secant and 11 on a 3-secant, so

$$
12B\le11C+\binom B2.
$$

This requires $B^2-47B+418\ge0$. The left side is $-24$ at $B=13$ and decreases through $B=19$, excluding this size.

## Excluding 22 points

At $k=22$ one again has $B+C=19$. The incidence total gives $308=183+B+2C+3t_4$, so $3\mid B$. The 161 exterior points satisfy $a-b\equiv2\pmod3$. Thus $a+2b\ge2$, giving $12B+22C\ge322$ and $B\le9$.

The same congruence implies $b+\binom a2\ge1$ and $b+3\binom a2\ge1+a$. Check $a=0,1,2$ directly. Both inequalities hold for $a\ge3$. Summing gives

$$
161\le11C+\binom B2,\qquad 161+12B\le11C+3\binom B2.
$$

In the first inequality the right side equals 158 at $B=6$ and 146 at $B=9$. At $B=3$ the second inequality would give $197\le185$. This forces $B=0$, $C=19$, $t_4=29$ and $t_1=135$.

The pencil identity at an exterior point is now $2b+3d=8$, so $(b,d)$ is either $(1,2)$ or $(4,0)$. The 19 three-secants have 209 incidences with exterior points. Exactly 16 exterior points have $b=4$.

At a selected point $2b+3d=21$, so $b$ lies in $\{0,3,6,9\}$. If $n_j$ counts selected points with $b=3j$, incidences and ordered pairs of three-secants give

$$
\sum n_j=22,\qquad \sum 3j n_j=57,\qquad
\sum 3j(3j-1)n_j=19\cdot18-16\cdot12=150.
$$

Subtracting twice the second equality from the third gives $n_2+3n_3=2$. Thus $(n_0,n_1,n_2,n_3)=(5,15,2,0)$.

Let $A$ be the five selected points with $b=0$. On each four-secant, all ten exterior points have $b=1$. The 19 three-secants each intersect the four-secant once, so its four selected points have $b$-values summing to nine. Dividing by three gives four numbers in $\{0,1,2\}$ with sum three. Exactly one or two of them are zero.

Each point of $A$ lies on seven four-secants. Counting its 35 incidences with the 29 four-secants shows that exactly six of these lines contain two points of $A$. Yet every pair of points of $A$ spans a four-secant. There are no two-secants, and no point of $A$ lies on a three-secant. Since each four-secant contains at most two points of $A$, the ten pairs require ten different lines. The contradiction excludes 22 and proves the bound.
