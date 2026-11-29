# Reconstructing a bounded blocking set from line residues

Fix a finite projective plane of order $q$ and an integer $m\ge1$ coprime to $q$. Write $v=q^2+q+1$. For a $k$-element set $S$, every line meets $S$ in one through $m+1$ points **if and only if** the lines can be labeled by integers $0\le w_\ell<m$ satisfying all three equations below. Here $s_p$ is one at a point in $S$ and zero elsewhere.

$$
\begin{aligned}
\sum_\ell w_\ell &\equiv k(q+1)-v \pmod m,\\
\sum_\ell w_\ell(m-w_\ell) &=(m+2)k(q+1)-k(k+q)-(m+1)v,\\
\sum_{\ell\ni p}w_\ell &\equiv k-q-1+q s_p\pmod m \qquad(\text{every point }p).
\end{aligned}
$$

For $m\ge2$ a labeling and $k$ determine the candidate $S$ uniquely. Select the points whose pencil sum is $k-1$ modulo $m$. The resulting set must have cardinality $k$, and exterior points must have the other prescribed residue. A positive label $w$ forces line load $1+w$. A zero label allows one or $m+1$. This gives an existence test over line labels alone in arbitrary finite planes. [Lean equivalence and fixed-size reconstruction](CapReconstruction.lean)

## Proof

If a line has load $x$, set $w=(x-1)\bmod m$. The total and pencil congruences follow by counting incidences. Writing $t=x-1$, we have $w(m-w)=t(m-t)$ for $0\le t\le m$. The quadratic equation now follows from $\sum x=k(q+1)$ and $\sum x^2=k(k+q)$.

Conversely, sum the pencil congruence over one line $\ell$. Every label appears once, with $q$ extra copies of $w_\ell$. Substitution of the total congruence gives $q(x_\ell-1-w_\ell)\equiv0\pmod m$. Cancel $q$ to recover each line residue. For any integer $t\equiv w\pmod m$ with $0\le w<m$,

$$
t(m-t)\le w(m-w).
$$

Outside $[0,m]$ the left side is negative. Inside the interval equality occurs at $t=w$ and also at $t=m$ when $w=0$. The quadratic equation makes the sum of these nonnegative differences zero. Equality therefore holds on every line. For $m\ge2$ the two pencil residues differ by the unit $q$, which identifies membership.

When $m=1$ the asserted cap is two and the moment equation is impossible for $q\ge2$. For $q=m=2$, the all-zero labels meet the residue and moment conditions for both a line and a triangle of three vertices in the Fano plane. The triangle misses the line with equation $x+y+z=0$. This witnesses the role of coprimality. [Typed Fano plane example](FanoSharp.lean) · [Seven-point coordinate check](FanoCoordinates.lean)

## Earlier results

The underlying double count is the classical projective incidence identity. Balister, Bollobás, Füredi and Thompson use binary point-line reconstruction and intersection moments. Dodunekov and Simonis describe hyperplane weight transforms, and Rousseva and Landjev study modular transforms with a modulus tied to the field order. The literature search found no statement of the three tests together for arbitrary finite planes and every modulus coprime to their order. The equivalence itself leaves open whether suitable labels exist with an absolute cap. [Balister et al., Lemmas 1 and 3](https://www.memphis.edu/msci/people/pbalistr/projectiveplane.pdf) · [Dodunekov and Simonis, Definition 15](https://www2.math.ethz.ch/EMIS/journals/EJC/Volume_5/PDF/v5i1r37.pdf) · [Rousseva and Landjev](https://journals.rcsi.science/0032-9460/article/view/166608)
