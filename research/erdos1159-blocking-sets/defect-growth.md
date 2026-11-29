# How many lines have intermediate size?

Suppose $S$ has size $k$ and meets every line of a finite projective plane of order $q$ in one to four points. Let $B,C$ count the two- and three-secants and let $D$ be their union as a set of lines. Put $d=|D|=B+C$.

For $q\ge11$ and $d>0$, there is an integer $j\ge1$ such that $d=q+j$ and $q\le j^2+7j+13$. Thus $d-q$ grows at least as $(\sqrt{4q-3}-7)/2$. [Lean theorem](BlockingFourDefectGrowth.lean#L347)

The incidence moments give $(2k-4q-5)^2+8d=24q+9$. Counting through a selected point also gives $k\le3q+4$. The positive gap theorem gives $d\ge q$ for $q\ge5$. At each exterior point let $a,b$ count the incident two- and three-secants and put $z=a+b$. The pencil through the point gives $a-b\equiv k-q-1\pmod3$. [Initial gap](BlockingFourOrder13.lean#L189)

## When the exterior residue vanishes

Here $a\equiv b\pmod3$. At an exterior point,

$$
2z+a(a-1)+b(b-1)\le2z(z-1).
$$

For $z\ge3$ use $2z\le z(z-1)$ and $a(a-1)+b(b-1)\le z(z-1)$. The remaining possibilities are $z=0$ or $(a,b)=(1,1)$. At selected points the same inequality holds after omitting $2z$ on the left. Sum over the plane. Every ordered pair of distinct lines meets once, and each line of $D$ contains at least $q-2$ exterior points. Hence

$$
2(q-2)d+B(B-1)+C(C-1)\le2d(d-1).
$$

The inequality $2(B^2+C^2)\ge d^2$ now gives $4q\le3d+6$. Writing $d=q+j$ yields $q\le3j+6$.

## When the exterior residue is nonzero

Every exterior point lies on at least one line of $D$. Take $j=d-q$. The desired quadratic bound follows directly if $j+3>q$, so assume $j+3\le q$.

If $D$ contained every line through a point $p$, exactly $j-1$ of its lines would be off that pencil. On each pencil line one can choose an exterior point distinct from $p$ and away from those $j-1$ lines. At that point the nonzero residue determines whether its only incident line of $D$ is a two- or three-secant. Thus every pencil line has the same size. The four possible values of $k$ are $q+2,2q+2,2q+3,3q+3$. The middle two give $d=3q+1$ in the moment identity, contradicting $j+3\le q$. The other two give $(2k-4q-5)^2=(2q+1)^2>24q+9$. Thus $D$ contains no complete pencil.

For each point $p$ choose a line through it outside $D$. All $q+j$ lines of $D$ meet that line, and at least $q-3$ of its points are exterior and require covering. Counting the extra incidences available at $p$ bounds $z(p)$ by $j+4$. There are at least $q^2+q+1-k$ covered points. On each covered point, $z(z-1)\le(j+4)(z-1)$. Summing and using $k\le3q+4$ gives

$$
(q+j)(q+j-1)
\le (j+4)\big[(q+j)(q+1)-(q^2+q+1-k)\big]
\le(j+4)(j+3)(q+1).
$$

The left side is at least $q(q-1)=(q-2)(q+1)+2$. Integrality gives $q-1\le(j+4)(j+3)$ and hence $q\le j^2+7j+13$. If $j=0$, only $q=11,12,13$ survive. The moment identity would make $16q+9$ a square, and none of 185, 201 or 217 is a square. The zero-residue case also excludes $j=0$.

Bruen's classical bound directly treats a nontrivial blocking set and, by duality, a nontrivial line cover of every point. In the nonzero-residue case here, the intermediate lines need only cover the exterior of $S$. Sharpness of the growing bound remains open. [Bruen](https://doi.org/10.1137/0121041) · [Related modular stability results of Szőnyi and Weiner](https://arxiv.org/abs/1901.09649)
