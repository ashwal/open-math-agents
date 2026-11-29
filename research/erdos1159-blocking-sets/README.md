# Bounded blocking sets and Erdős problem 1159

A blocking set meets every line of a finite projective plane. Erdős asked whether, in every plane, some blocking set meets each line in at most an absolute constant number of points. Write the **cap** of a blocking set for the largest of its line intersections.

**In the projective plane over the field of 13 elements, a blocking set with cap four can have only the identity as a projective symmetry.** The minimum cap among blocking sets with a nonidentity projective symmetry is exactly five. Five is attained separately in each of the three conjugacy classes of order-three subgroups. The unrestricted minimum in this plane remains four or five. [Erdős problem 1159](https://www.erdosproblems.com/1159)

**The minimum cap in this plane is exactly five at every prescribed size from 21 through 25 and from 34 through 46.** Any blocking set with cap four must have **26 to 33 points** and trivial projective stabilizer. In an arbitrary plane of order 13 the incidence bounds are 23 to 34. [Size 23](size23/README.md) · [Size 24](size24/README.md) · [Size 25](size25/README.md) · [Size 34](size34/README.md) · [Abstract-plane bounds](BlockingFourOrder13.lean#L590) · [Large witnesses](LocalCapFive.lean)

## The minimum cap at prescribed sizes

At size 21 the exact result already follows from Blokhuis’s prime-plane bound and the classification of Blokhuis, Brouwer and Wilbrink. A set containing a whole line has cap 14, a minimum Rédei blocker has an eight-secant, and the unique minimum non-Rédei blocker has cap five. At size 22 the cap-four exclusion follows from the abstract-plane incidence theorem. At size 23, a putative cap-four blocker has a selected point on at least six tangents. At size 24 it has one on at least five tangents. At these points the remaining selected points occupy only eight or nine lines. In coordinates with a tangent at infinity, the polynomial for the remaining affine points must vanish on the full field grid. Its highest homogeneous components reduce the size-23 search to three projective pencils and the size-24 search to ten. Direct line counts then exclude every candidate. [23-point computation](size23/README.md) · [24-point computation](size24/README.md)

The known 21-point example has twelve five-secants. A five-secant contains nine exterior points, so their union forbids at most $9\cdot12$ of the 162 exterior points. Adding an exterior point off that union preserves cap five. If the set has size 21 or 22, at most two lines through such a point currently have four selected points. Indeed, the 14 lines through it each start with at least one, and each four-secant accounts for three further points. Thus the numbers of five-secants at sizes 21, 22, and 23 are at most 12, 14, and 16 along this construction. These forbid at most 108, 126, and 144 exterior points out of 162, 161, and 160 respectively. This extends the old example to every size through 24. An independent 24-point example was published by Illés and Pisinger. [Blokhuis, Brouwer and Wilbrink](https://doi.org/10.1515/advg.2003.2003.s1.245) · [Illés and Pisinger](https://doi.org/10.1023/A:1026517829321)

At size 25, counting incidences gives at least three selected points on five or more tangents each. Choose two and send their joining line to infinity. A coefficient identity on the finite-field grid leaves 9, 20, or 91 possible distributions of points among parallel lines, according to the number of marked points at infinity. Two independent axis normalizations reduce the full plane search to 4,441 pairs of such distributions. Exhausting them rules out cap four. Lean proves the general grid identity. The coordinate enumeration has standalone native verifiers. [Proof and reproduction](size25/README.md) · [Grid identity and homogeneous version](coefficient-tests.md)

Explicit nested coordinate examples attain cap five at **every size from 21 through 46**. They extend the classical 21-point Blokhuis–Brouwer–Wilbrink set through 30, the 24-point Illés–Pisinger set through 42, and a third example through sizes 35–46. The 46-point endpoint has a full projective stabilizer of order three and every exterior point lies on a five-secant. It is a complete arc. Its 183 lines have counts 34, 24, 13, 37 and 75 at loads one through five. An earlier published 49-point arc misses five lines. All three Lean certificates verify every one of the 183 lines and each prefix spectrum without axioms. The abstract size bound of 34 for cap four makes five optimal at sizes 35–46. The field-plane exclusion at 34 extends that exact range to 34–46. [21–30](NestedCapFive.lean) · [24–42](IPExtension.lean) · [35–46](LocalCapFive.lean) · [Full stabilizer and completeness](verify_46.py) · [Published arc coordinates](https://epub.uni-bayreuth.de/3394/1/arcs_in_PG_2_13.pdf)

At size 34 the abstract incidence constraints permit three, six or nine two-secants. All three cases are impossible in the field plane. The three-line exclusion checked all 792 normalized pencils. The six-line exclusion checked all 1,107 arrangements, each with an independent LRAT proof. In the final nine-line case, the census with at most three concurrent lines covers 405,923 projective classes. Of those, 199,378 required a finite search. Additional coordinate searches handled four and five concurrent lines. The result gives a sharp minimum cap of five at size 34. [Three-line case](size34/README.md) · [Six-line case](size34/six/README.md) · [Nine-line case](size34/nine/README.md)

The same incidence method yields an exact criterion for any cap $m+1$ in a finite plane whose order is coprime to $m$. Line residues, their quadratic moment and each point's pencil sum characterize the permitted line loads. For $m\ge2$ they reconstruct the candidate set at fixed cardinality. [Proof and prior work](residue-reconstruction.md) · [Lean theorem](CapReconstruction.lean)

## Witnesses for cap five

The same classical 21-point set attains cap five for all three types of order-three subgroup. Blokhuis, Brouwer and Wilbrink constructed it in 2003 and proved uniqueness up to projective equivalence among minimum-size non-Rédei blocking sets in this plane. Its spectrum at loads one through five is $(126,36,0,9,12)$. The coordinate certificate checks the three symmetries, their orders, their fixed-point counts, all lines and all private tangents. The new exclusion supplies the lower bound on cap under prescribed symmetry. The example and the minimum cardinality are prior work. [Blokhuis, Brouwer and Wilbrink, §5.3](https://doi.org/10.1515/advg.2003.2003.s1.245) · [Axiom-free certificate](Sporadic21.lean)

The search also checked three other inclusion-minimal examples. Through every selected point there is a line meeting the set only there. Removing that point uncovers the line.

| Order-three symmetry | Points | Lines containing 1, 2, 3, 4, 5 selected points | Witness |
| --- | ---: | --- | --- |
| Singer, with no fixed point | 30 | 69, 48, 27, 21, 18 | Ten orbits of three points |
| Split, with three fixed points | 24 | 117, 9, 33, 18, 6 | Illés–Pisinger, in diagonal coordinates |
| Homology, fixing a line pointwise and a center off it | 31 | 70, 37, 28, 34, 14 | Thirteen orbits |

The coordinate certificates enumerate all 183 lines, count their intersections, verify a tangent at each selected point, and check invariance under the displayed projectivity. Lean verifies the three certificates without axioms. [Lean certificates](CapFive.lean) · [Full coordinates](witnesses.json)

Illés and Pisinger already had the 24-point cap-five blocker in 1997. Innamorati's 2026 construction in the same 61 Singer orbits has 33 points and cap six. In the indexing of that paper's §6, the classical 21-point set can be written as the union of seven orbits, with indices $0,1,2,14,15,48,49$. [Illés and Pisinger](https://doi.org/10.1023/A:1026517829321) · [Recovered 1997 coordinates](https://github.com/pw/erdosproblemaday-verification/blob/5b3b73db0f05e2534f8c979a293dee2ec8854c11/1159/1159-klein-blocks-pg2-11-and-the-q13-question/referee/q13/ip24.json) · [Innamorati, §6 and Table 18](https://doi.org/10.3390/math14071137)

For the order-three subgroup of a fixed Singer cycle, exactly 61 labeled 21-point sets attain the minimum, all cyclic translates of those seven orbits. Exhaustion in two coordinate systems gives the same count. [Enumeration and geometric identification](singer-minimum/README.md)

There is also a restriction relative to the 24-point Illés–Pisinger example. Every cap-four blocker shares at most 16 points with any projective copy of that set. For each way of removing up to seven of its points, the verifier tests whether the remaining points can be extended by any subset of the other 159 points. It rejects a selection as soon as a line would exceed four and branches over the available points of an uncovered line. All possibilities were exhausted. [Overlap computation](overlap.cpp)

## Excluding projective symmetries at cap four

The order of PGL(3,13) is $13^3(13^3-1)(13^2-1)$. Its odd prime divisors are 3, 7, 13 and 61. There are seven conjugacy classes of subgroups of these orders.

- For order three, lift a generator to a matrix $A$ with $A^3=aI$. When $a$ is a cube, rescale to make $A^3=I$. The three cube roots of unity lie in the base field, so a nonidentity projectivity either has a repeated eigenvalue or has three distinct eigenvalues. When $a$ is a noncube, $X^3-a$ is irreducible. Inversion interchanges the two noncube cosets, and multiplying $A$ by a scalar accounts for the cube factor. This leaves one irreducible subgroup class.
- Orders 7 and 61 are coprime to 12, so a generator lifts to a matrix of the same order. The multiplicative order of 13 modulo 7 is two, and modulo 61 it is three. Thus the nontrivial eigenvalues occupy a conjugate pair and a rational eigenline in the first case, or a conjugate triple in the second. Changing the subgroup generator identifies all primitive eigenvalues up to conjugacy.
- A generator of order 13 scales to a unipotent matrix. Its nontrivial Jordan types are $2+1$ and $3$.

For each representative, a candidate set is a union of point orbits. The verifier computes how many points each orbit contributes to each line. From any partial selection it discards orbits that would put five points on a line. It then takes one uncovered line and branches over every remaining orbit that meets it. Every valid extension must appear in one of those branches. All seven searches exhaust their branches. Cauchy's theorem gives the 2-group conclusion. These are exhaustive finite computations. The proof of their connection to the group classification is above. [Reproduce the search](verify_order13.py)

It remains to exclude an involution. If $A$ lifts an involution then $A^2=aI$ with $a\ne0$. Taking determinants shows that $a$ is a square since the dimension is odd. After rescaling, $A$ is diagonalizable with eigenvalues $1,-1$. Interchanging the signs if necessary gives a single projective conjugacy class, represented by $(x,y,z)\mapsto(x,y,-z)$. It fixes a center and a line, and it pairs the other 168 points.

The involution verifier enumerates the possibilities for the marked points of the fixed line, the center, and the number of antipodal pairs on each of the 14 lines through the center. Every surviving case is tested against the individual lines by exact enumeration. The independent replay excluded all 1,171 profiles with the center absent and all 1,568 with it present. As a control, the same search found a cap-five set and verified it by direct incidence on all 183 lines. This excludes the last possible prime-order symmetry, and every nontrivial finite stabilizer contains an element of prime order. [Full argument, code and replay output](involution/README.md)

Braun's earlier orbit searches concern arcs of prescribed size, where a line may be empty. An October 2026 search specific to blockers had already excluded split order three and several larger orders. Its order-13 log recorded timeouts for Singer order three and for involutions. The results here settle both cases and include the order-three homology class. [Braun](https://doi.org/10.61091/jcmcc124-50) · [October search log](https://github.com/pw/erdosproblemaday-verification/blob/5b3b73db0f05e2534f8c979a293dee2ec8854c11/1159/1159-klein-blocks-pg2-11-and-the-q13-question/orbitzoo/orbitzoo_q13.log)

## Bounds that hold in every projective plane

Suppose a set of $k$ points meets every line in one to four points in a plane of order $q\ge5$. Let $d$ count the lines that contain two or three selected points. The incidence identities give

$$
(2k-4q-5)^2+8d=24q+9.
$$

Either $d=0$ or $d\ge q$. In particular the positive case satisfies $(2k-4q-5)^2\le16q+9$. The proof counts lines through points outside the blocking set modulo three. It uses the projective plane axioms alone. [Gap theorem](BlockingFourOrder13.lean#L189)

For $q\ge11$ and $d>0$, write $d=q+j$. Then $j\ge1$ and $q\le j^2+7j+13$. Thus the number of intermediate lines exceeds $q$ by at least $(\sqrt{4q-3}-7)/2$. If $k\equiv q+1\pmod3$, then $3d\ge4q-6$ for every $q\ge5$. The general growth bound also covers cases where the intermediate lines leave some points uncovered. [Proof](defect-growth.md) · [Lean theorem](BlockingFourDefectGrowth.lean#L347)

For $q=13$, the integer 321 lies strictly between consecutive squares, so $d$ is positive. Further counts of lines through marked and unmarked points give **$23\le k\le34$** for any cap-four blocker in any plane of order 13. These bounds give necessary conditions for the unrestricted existence question. [Proof of the size bounds](order13-size.md) · [Lean theorem](BlockingFourOrder13.lean#L590)

For a prescribed line at infinity and an affine set $A$, let $F$ consist of directions with at least one empty affine line. Let $M$ be the largest load on an affine line, and put $K=\max(1,M,|F|)$. Call a direction safe when every line in that direction has fewer than $K$ points of $A$. The best possible cap after adding points at infinity is exactly $K$ if all forced directions are safe and at least one safe direction exists. Otherwise it is $K+1$. The Lean development also counts the completions of each size and proves an equivalence between the original conjecture and an affine formulation with one exceptional direction. The tangent argument for a minimal blocking set is classical. [Lean proofs](Blocking1159.lean) · [Blokhuis and Brouwer](https://doi.org/10.1112/blms/18.2.132)

Erdős, Silverman and Stein proved a logarithmic bound for arbitrary planes. Bruen and Fisher showed that cap three is impossible in order at least five, and constructed cap-four examples in the finite-field planes of orders $3^r$ for $r\ge2$. The absolute-constant problem remains open. [Erdős, Silverman and Stein](https://users.renyi.hu/~p_erdos/1983-07.pdf) · [Bruen and Fisher](https://msp.org/pjm/1974/53-1/pjm-v53-n1-p06-p.pdf) · [Asgarli, Ghioca and Yip](https://doi.org/10.1007/s10623-026-01958-z)

## Reproduction

Use Python 3.10 or newer. Put the Lean and Lake executables from the pinned formal-conjectures toolchain on the path. The Lean replay expects a checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib dependencies.

```sh
python3 verify_lean.py /path/to/formal-conjectures
python3 verify_order13.py
python3 verify_46.py
sh involution/verify.sh
sh singer-minimum/verify.sh
python3 verify_affine_completion.py
python3 verify_overlap.py
python3 size23/verify.py
python3 size23/all_charts.py
sh size24/verify.sh
python3 size24/independent.py
sh size25/verify.sh
python3 size25/independent.py
python3 size34/spectrum.py
python3 size34/verify.py
python3 size34/six/verify.py
python3 size34/nine/verify.py
```

The affine completion test compares the criterion with direct projective incidence for all 2,105,472 point sets across PG(2,2), PG(2,3) and PG(2,4). The overlap computation requires a C++20 compiler.

The order-three homology exclusion also has an independent SAT encoding. It gives 71 variables and 114,843 clauses directly from the original 183 lines, with no geometric pruning or size restriction. The resulting LRAT certificate was independently accepted by `lrat-check`. The larger intermediate files can be regenerated locally. [Encoding](orbit_sat.py) · [Checker revision](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

```sh
python3 orbit_sat.py homology13.cnf
cadical -q --lrat --no-binary homology13.cnf homology13.lrat
lrat-check homology13.cnf homology13.lrat
```

CaDiCaL returns exit status 20 on this unsatisfiable input. Three independent GPT-6.2 Astra agents worked at Medium on proof, counterexample and prior-art searches.
