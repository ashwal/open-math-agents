# Involutions in the projective plane of order 13

A blocking set in $\mathrm{PG}(2,13)$ invariant under a projective involution has maximum line load at least five. The supplied 33-point example attains five. Its numbers of lines at loads one through five are 58, 42, 36, 23 and 24. [Coordinates](positive.json)

## Reproduce the computation

Run `sh verify.sh` with Python 3.10 or newer and a C++17 compiler supporting `unsigned __int128`, such as Clang or GCC. The variables `PYTHON` and `CXX` select the executables. The reference replay took about 43 seconds and produced digest `95409466e3977595da740e8b5115308802e7f3fcf8c8c88b5ad2a663298d892e`. [Expected output](expected.log)

## Why the search is exhaustive

1. A lift $M$ of a projective involution satisfies $M^2=aI$. Taking determinants gives $\det(M)^2=a^3$, so $a$ is a square. Rescaling gives $M^2=I$. In odd characteristic a nonidentity projective involution has both eigenvalues $1,-1$. Up to rescaling and a change of coordinates there is one class, represented by $(x,y,z)\mapsto(x,y,-z)$.

2. Take $z=0$ as its fixed axis and $(0,0,1)$ as its center. The affine involution sends $v$ to $-v$. Each of 14 rays through the center contains six antipodal pairs. For ray $j$, write $a_j$ for selection of its axis point, $c$ for selection of the center, and $k_j$ for the number of selected pairs. The radial line has load $a_j+c+2k_j$. The axis contains one to four marked points. With $c=1$, every $k_j$ is zero or one. With $c=0$, $k_j$ is zero or one on a marked ray, and one or two on an unmarked ray. Thus one bit per ray records the choice for a given axis pattern and center flag.

3. The transformations induced by $\mathrm{GL}(2,13)$ on the first two coordinates commute with the involution. They give all 2,184 permutations of $\mathrm{PGL}(2,13)$ on the 14 directions. The verifier explicitly partitions all axis subsets of sizes one to four into six orbits. For each representative, its stabilizer partitions all $2^{14}$ ray profiles for each center flag. The program checks the orbit cardinalities and complete coverage. [Profile generator](verify.py)

4. If $s$ points are selected and $x_l$ is their load on line $l$, the incidence identities are $\sum_l x_l=14s$ and $\sum_l x_l(x_l-1)=s(s-1)$. The initial size test is $56s-732\ge s(s-1)$, obtained by summing $(x_l-1)(4-x_l)\ge0$. The axis and all radial line loads are known for a fixed profile. The other lines occur in 84 pairs, six for each direction. If $N=\sum_j k_j$, the six loads for direction $j$ sum to $N-k_j+6a_j$. The verifier enumerates every six-tuple of loads from one to four with this sum. After subtracting the fixed lines' contributions, it checks by integer arithmetic whether the required ordered-pair count can be attained. Any possible blocker passes this test.

5. For each surviving profile the native program enumerates the actual antipodal pairs on the occupied rays. Multiplying all affine points by a common nonzero scalar preserves a radial profile and the axis marks, so the first occupied ray needs only one representative per scalar orbit. Distinct antipodal pairs on a given ray have disjoint supports among the 84 line pairs. The search rules out a selection that would overload a line and backtracks when an uncovered line is unreachable. If exactly one remaining ray can reach an uncovered line, that ray's unique pair reaching it is mandatory. Every branch meeting these conditions is explored. [Native search](enum.cpp)

6. A second implementation computes incidence from homogeneous dot products. It validates all 183 lines, both lines in each pair, and every native incidence column. The verifier checks the supplied cap-five witness, uses the same native search to find a cap-five witness from its profile, and checks the resulting point set on all 183 lines.

The replay excludes 1,171 profiles with the center absent and 1,568 with it present, visiting 95,013,663 and 51,187,680 search nodes respectively. Combined with the odd prime-order cases, this forces every hypothetical cap-four blocking set in this plane to have trivial projective stabilizer. [Other prime orders](../README.md)
