# Excluding six two-secants at size 34

A 34-point blocking set in $\mathrm{PG}(2,13)$ with cap four cannot have six two-secants. This excludes the spectrum $(75,6,19,83)$. A native enumeration excluded all 1,107 cases in 1,685,326 search nodes. A second Boolean encoding produced 1,107 independently checked LRAT proofs. [Abstract side-weight theorem](../../SideWeight34.lean) · [Remaining spectrum](../README.md)

## Which arrangements suffice

Write $a,b$ for the numbers of two- and three-secants through a point, and $s$ for its membership indicator. On the union of the six two-secants, the nonnegative integer $w=(b+2a+s-4)/3$ sums to one along each two-secant. Each of the six lines therefore has a unique distinguished point of weight one. Ordinary points have $b=4-2a-s$, and distinguished points have $b=7-2a-s$. At most three two-secants concur, every triple concurrence is distinguished, and no two triple concurrences share a line.

Regard the six lines as six dual points. These contain a projective frame. Pick a triangle $ABC$. A further point off all three sides supplies the frame. If all three remaining points lie on the sides, two are interior points on different sides, since no four points are collinear. For $D$ on $AB$ and $E$ on $AC$, the four points $B,C,D,E$ form a frame.

Send the frame to the three coordinate points and $(1,1,1)$. This leaves $\binom{179}{2}=15,931$ possible normalized six-sets. Testing all their ordered frames enumerates precisely which normalized six-sets are equivalent. Grouping the lines by distinguished point forces every triple concurrence into a group. Pair or leave single the remaining lines in all possible ways.

| Triple concurrences | Eligible six-sets | Projective classes | Groupings per class |
| ---: | ---: | ---: | ---: |
| 0 | 4,015 | 26 | 76 |
| 1 | 7,920 | 31 | 4 |
| 2 | 363 | 6 | 1 |

There are 2,106 groupings in the 63 classes. Their stabilizers reduce these to 1,107 cases. An independent frame implementation reconstructs every eligible six-set, grouping, forced intersection and orbit size. [Primary coverage](arrangements.py) · [Groupings](jobs.py) · [Independent coverage](coverage.py)

## Restrictions on the 19 three-secants

Set $v=(b+2a+s-1)/3$. Away from the six two-secants this is $\lfloor b/3\rfloor$. On their union it equals $1+w$. For $X=b+2a$, line-pair incidence gives $\sum X^2=13(19+4\cdot6)+(19+2\cdot6)^2$. Summing the pointwise identity $18\binom{v}{2}=X^2-5X+4+2sX-4s$ gives $\sum\binom{v}{2}=6$. If $f$ points are distinguished, the total remaining off the six lines is $6-f$.

An ordinary double intersection forbids every three-secant through it. A distinguished double permits two or three, and a triple permits zero or one. At a point on just one of the six lines, an ordinary point permits one or two and a distinguished point four or five. Off all six, the allowable values are $0,1,3,4,6,7,9,10$, subject to the total above. At every point the selected status is equivalent to $b\equiv a\pmod3$.

The native search branches over candidate three-secants and the distinguished points on singleton lines. It propagates these domains, requires exactly two selected points on each two-secant, and checks 34 selected points altogether. Its sorted transcript SHA-256 is `9b5e497c9d6903ae9e4de4178bdd001939346826464df23f77a1f67c65bc1092`. [Native solver](six.cpp)

A separate CNF uses cardinality thresholds for candidate three-secants, one variable for each selected point, and the point domains above. Each threshold is constrained in both directions. CaDiCaL produced an ASCII LRAT proof for each case. The public checker accepted all 1,107 proofs, totaling 1,924,055,886 bytes in this run. The SHA-256 of the ordered list of CNF hashes, one hexadecimal hash and newline per case, is `5b2c05d99c6c4e1fcbe012855e9418ec382e478d7921fd0fdeb2e1c794a473eb`. The files are generated in temporary directories and discarded after checking. [Cardinality encoding](cardinality.py) · [Proof generation and checking](verify_lrat.py) · [Checker source revision](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

## Reproduction

Use Python 3.10 or later and a C++17 compiler. The first command regenerates both coverage checks and the native search. The second also regenerates and checks every LRAT proof. Supply local executable paths or commands available on the path.

```sh
python3 verify.py
python3 verify.py --lrat cadical lrat-check --jobs 2 --limit 120
```

Use `--check-cnf` to recompute the complete CNF manifest. A timed-out proof makes the verifier exit unsuccessfully.
